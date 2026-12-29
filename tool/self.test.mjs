import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import test, { describe } from "node:test";
import { fileURLToPath } from "node:url";

// each stage's tung port must print exactly what its haskell oracle doth, on
// every tracked tung file and on the edge cases beside the ports. the lexer's
// port cutteth a source into the pieces `tung --pieces` printeth, with each
// utf-16 span, kind, and literal's value. `self/edges.txt` holdeth unlexed
// rests, unclosed literals and comments, wrong escapes, astral characters, and
// every space the lexer knoweth. the parser's port giveth the syntax, or the
// failures, with the roles, scopes, and tree that `tung --parse` printeth. each
// line of `self/parse_edges.txt` is a source of its own, where `↵` standeth for
// a line's end, and together they reach every failure that the grammar can
// report and each way that recovery resumeth. the tidier's port giveth the tidy
// form, or the refusal, that `tung --tidy-stdin` doth, and `self/tidy_edges.txt`
// holdeth its edge cases, the haskell tidier's own tests among them. the universe
// solver's port answereth questions about levels as `tung --levels` doth, those
// of `self/universe_edges.txt` and random ones from fixed seeds. the
// normaliser's port readeth what `tung --core` printeth of a module and giveth
// the normal forms that `tung --normal` doth, for `self/normalise_edges.tung`,
// which hath each rule, and for some of the library. a port loadeth its library once
// for each run, so one run taketh many files.
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const executable = process.env.TUNG_EXECUTABLE;
const sources = [
  ...execFileSync("git", ["ls-files", "--cached", "--", "*.tung"], {
    cwd: root,
    encoding: "utf8",
  })
    .split("\n")
    .filter((file) => file && fs.existsSync(path.join(root, file))),
].sort();

// a run that outlasteth its limit is stopped, and its test faileth.
function run(args, { timeout = 120000, input = "" } = {}) {
  assert.ok(executable, "TUNG_EXECUTABLE nameth the built compiler");
  return new Promise((resolve, reject) => {
    const child = spawn(executable, args, { cwd: root, timeout });
    let output = "";
    let error = "";
    child.stdout.setEncoding("utf8").on("data", (chunk) => (output += chunk));
    child.stderr.setEncoding("utf8").on("data", (chunk) => (error += chunk));
    child.on("error", reject);
    child.on("close", (status, signal) =>
      signal
        ? reject(new Error(`${args.join(" ")} stopped by ${signal}`))
        : resolve({
            output,
            error: error.replace(/^note: .*\n/gm, ""),
            status,
          }),
    );
    // a child that readeth no input may end before its input is written.
    child.stdin.on("error", () => {});
    child.stdin.end(input);
  });
}

// checking the ports once fileth their imports' interfaces, so the runs beside
// each other do not check them again.
test.before(async () => {
  for (const port of [
    "self/token.tung",
    "self/parse.tung",
    "self/tidy.tung",
    "self/universe.tung",
    "self/normalise.tung",
  ])
    assert.deepEqual(await run(["--check", port], { timeout: 600000 }), {
      output: "type ok\n",
      error: "",
      status: 0,
    });
});

// the files dealt into one hand for each processor, the largest first, so the
// hands end at about the same time.
function deal(files) {
  const hands = Array.from({ length: os.availableParallelism() }, () => ({
    size: 0,
    files: [],
  }));
  const sized = files.map((file) => ({
    file,
    size: fs.statSync(path.join(root, file)).size,
  }));
  for (const { file, size } of sized.sort((a, b) => b.size - a.size)) {
    const least = hands.reduce((a, b) => (b.size < a.size ? b : a));
    least.files.push(file);
    // every file costeth a little beside its text.
    least.size += size + 500;
  }
  return hands.map((hand) => hand.files).filter((hand) => hand.length);
}

// a port endeth each file's output with `end`, which no output holdeth.
async function compare(port, oracle, files, end = "\n") {
  const oracles = [];
  for (const file of files) oracles.push(await oracle(file));
  const { output, error, status } = await run([port, ...files], {
    timeout: 600000,
  });
  assert.deepEqual([error, status], ["", 0]);
  const outputs = output.split(end === "\n" ? /(?<=^|\n)\n/ : end);
  assert.equal(outputs.pop(), "");
  assert.equal(outputs.length, files.length);
  for (const [index, file] of files.entries())
    assert.equal(
      outputs[index],
      oracles[index],
      `${port} differeth on ${file}`,
    );
}

const command = (flag) => async (file) => {
  const { output, error, status } = await run([flag, file]);
  assert.deepEqual([error, status], ["", 0], file);
  return output;
};

const tidy = async (file) => {
  const input = fs.readFileSync(path.resolve(root, file), "utf8");
  const { output, error } = await run(["--tidy-stdin"], { input });
  assert.equal(error, "", file);
  return output;
};

const compareParse = (files) =>
  compare("self/parse.tung", command("--parse"), files);
const compareTidy = (files) => compare("self/tidy.tung", tidy, files, "\0\n");

// each line of a file of edge cases, as a source of its own.
async function withEdges(edges, check) {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), "tung-edges-"));
  try {
    const lines = fs.readFileSync(path.join(root, edges), "utf8").split("\n");
    const files = lines.map((line, index) => {
      const file = path.join(folder, `${index}.tung`);
      fs.writeFileSync(file, line.replaceAll("↵", "\n"));
      return file;
    });
    await check(files);
  } finally {
    fs.rmSync(folder, { recursive: true });
  }
}

describe("the lexer's port", { concurrency: true }, () => {
  for (const [index, files] of deal([...sources, "self/edges.txt"]).entries())
    test(`cutteth hand ${index} of the sources as the lexer doth`, () =>
      compare("self/token.tung", command("--pieces"), files));
});

describe("the parser's port", { concurrency: true }, () => {
  for (const [index, files] of deal(sources).entries())
    test(`parseth hand ${index} of the sources as the parser doth`, () =>
      compareParse(files));

  test("parseth or refuseth each edge case as the parser doth", () =>
    withEdges("self/parse_edges.txt", compareParse));
});

describe("the tidier's port", { concurrency: true }, () => {
  for (const [index, files] of deal(sources).entries())
    test(`tidieth hand ${index} of the sources as the tidier doth`, () =>
      compareTidy(files));

  test("tidieth or refuseth each edge case as the tidier doth", () =>
    withEdges("self/tidy_edges.txt", compareTidy));
});

// a question of random constraints, conclusions, and levels, for `--levels`.
// each hand hath a seed of its own, so a failure cometh again.
function levelQuestions(seed, count) {
  const below = (limit) => {
    seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
    return (seed >>> 8) % limit;
  };
  const many = (count, make) => Array.from({ length: count }, make).join(" ");
  const question = () => {
    const names = [1, 2, 3, 5][below(4)];
    const atom = () =>
      below(5) === 0
        ? "zero"
        : `${below(2) ? "parameter" : "hole"} ${below(names)}`;
    const level = (depth) => {
      const kind = depth === 0 ? 0 : below(20);
      if (kind < 8) return atom();
      if (kind < 15) return `next ${level(depth - 1)}`;
      return `max ${level(depth - 1)} ${level(depth - 1)}`;
    };
    const constraint = () =>
      `${below(10) < 3 ? "equal" : "below"} ${level(3)} ${level(3)}`;
    return [
      many([0, 1, 2, 3, 5, 8, 12][below(7)], constraint),
      many(below(4), constraint),
      many(below(names + 2), () => level(2)),
    ].join(" | ");
  };
  return Array.from({ length: count }, question).join("\n");
}

const compareLevels = (files) =>
  compare("self/universe.tung", command("--levels"), files);

describe("the universe solver's port", { concurrency: true }, () => {
  test("answereth each edge case as the solver doth", () =>
    compareLevels(["self/universe_edges.txt"]));

  for (const seed of [1, 2, 3, 4])
    test(`answereth random questions of seed ${seed} as the solver doth`, async () => {
      const folder = fs.mkdtempSync(path.join(os.tmpdir(), "tung-levels-"));
      try {
        const file = path.join(folder, "questions.txt");
        fs.writeFileSync(file, levelQuestions(seed, 300));
        await compareLevels([file]);
      } finally {
        fs.rmSync(folder, { recursive: true });
      }
    });
});

// each module's core is printed to a file, which the port readeth.
const compareNormal = async (modules) => {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), "tung-core-"));
  try {
    const cores = new Map();
    for (const [index, source] of modules.entries()) {
      const file = path.join(folder, `${index}.txt`);
      fs.writeFileSync(file, await command("--core")(source));
      cores.set(file, source);
    }
    await compare(
      "self/normalise.tung",
      (file) => command("--normal")(cores.get(file)),
      [...cores.keys()],
    );
  } finally {
    fs.rmSync(folder, { recursive: true });
  }
};

describe("the normaliser's port", { concurrency: true }, () => {
  for (const modules of [
    ["self/normalise_edges.tung"],
    ["self/kan_edges.tung", "tongue/test/fixture/universe_composition.tung"],
    ["library/homotopy/path.tung", "library/homotopy/quotient.tung"],
    ["tongue/test/fixture/match.tung"],
    [
      "library/algebra/power.tung",
      "library/class/functor/bifunctor.tung",
      "library/combinator.tung",
      "library/finite/one.tung",
      "library/mockingbird.tung",
      "library/class/functor/applicative.tung",
      "tongue/test/fixture/list_family.tung",
    ],
    [
      "library/calculus/eventually.tung",
      "library/class/equal_computed_to_equal.tung",
    ],
  ])
    test(`normaliseth ${modules.join(", ")} as the kernel doth`, () =>
      compareNormal(modules));
});
