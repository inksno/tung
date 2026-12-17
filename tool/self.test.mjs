import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import test, { describe } from "node:test";
import { fileURLToPath } from "node:url";

// each stage's tung port must print exactly what its haskell oracle doth.
// the lexer's port cutteth every tracked tung file, and the edge cases
// beside it, into the pieces `tung --pieces` printeth: every piece of a
// source, its utf-16 span and kind, with a literal's value. `self/edges.txt`
// holdeth unlexed rests, unclosed literals and comments, wrong escapes,
// astral characters, and every space the lexer knoweth. one check first
// fileth the port's imports.
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const executable = process.env.TUNG_EXECUTABLE;
const sources = [
  ...execFileSync("git", ["ls-files", "--cached", "--", "*.tung"], {
    cwd: root,
    encoding: "utf8",
  })
    .split("\n")
    .filter((file) => file && fs.existsSync(path.join(root, file))),
  "self/edges.txt",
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
        : resolve({ output, error: error.replace(/^note: .*\n/gm, ""), status }),
    );
    child.stdin.end();
  });
}

// checking the port once fileth its imports' interfaces, so the runs
// beside each other do not check them again.
test.before(async () => {
  assert.deepEqual(await run(["--check", "self/token.tung"], 600000), {
    output: "type ok\n",
    error: "",
    status: 0,
  });
});

describe("the lexer's port", { concurrency: os.availableParallelism() }, () => {
  for (const source of sources) {
    test(`cutteth ${source} as the lexer doth`, async () => {
      const oracle = await run(["--pieces", source]);
      assert.equal(oracle.status, 0);
      assert.deepEqual(await run(["self/token.tung", source]), oracle);
    });
  }
});
