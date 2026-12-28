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
// failure, that `tung --parse` printeth. each line of `self/parse_edges.txt`
// is a source of its own, and together they reach every failure that the
// grammar can report. a port loadeth its library once for each run, so one run
// taketh many files.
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
function run(args, timeout = 120000) {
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
    child.stdin.end();
  });
}

// checking the ports once fileth their imports' interfaces, so the runs beside
// each other do not check them again.
test.before(async () => {
  for (const port of ["self/token.tung", "self/parse.tung"])
    assert.deepEqual(await run(["--check", port], 600000), {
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

// a port's outputs end with an empty line each, and no output holdeth one.
async function compare(port, flag, files) {
  const oracles = [];
  for (const file of files) {
    const { output, error, status } = await run([flag, file]);
    assert.deepEqual([error, status], ["", 0], file);
    oracles.push(output);
  }
  const { output, error, status } = await run([port, ...files], 600000);
  assert.deepEqual([error, status], ["", 0]);
  const outputs = output.split(/(?<=^|\n)\n/);
  assert.equal(outputs.pop(), "");
  assert.equal(outputs.length, files.length);
  for (const [index, file] of files.entries())
    assert.equal(
      outputs[index],
      oracles[index],
      `${port} differeth on ${file}`,
    );
}

describe("the lexer's port", { concurrency: true }, () => {
  for (const [index, files] of deal([...sources, "self/edges.txt"]).entries())
    test(`cutteth hand ${index} of the sources as the lexer doth`, () =>
      compare("self/token.tung", "--pieces", files));
});

describe("the parser's port", { concurrency: true }, () => {
  for (const [index, files] of deal(sources).entries())
    test(`parseth hand ${index} of the sources as the parser doth`, () =>
      compare("self/parse.tung", "--parse", files));

  test("parseth or refuseth each edge case as the parser doth", async () => {
    const folder = fs.mkdtempSync(path.join(os.tmpdir(), "tung-parse-"));
    try {
      const lines = fs
        .readFileSync(path.join(root, "self/parse_edges.txt"), "utf8")
        .split("\n");
      const files = lines.map((line, index) => {
        const file = path.join(folder, `${index}.tung`);
        fs.writeFileSync(file, line);
        return file;
      });
      await compare("self/parse.tung", "--parse", files);
    } finally {
      fs.rmSync(folder, { recursive: true });
    }
  });
});
