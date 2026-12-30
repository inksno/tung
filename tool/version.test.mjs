import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

// a release hath one version, which `tongue/tung.cabal` owneth. every other
// file that nameth it must name the same, and the changelog must tell of it.
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const read = (file) => fs.readFileSync(path.join(root, file), "utf8");
const version = /^version: *(\S+)$/m.exec(read("tongue/tung.cabal"))?.[1];

test("the version hath three parts, as npm needeth", () => {
  assert.match(version ?? "", /^\d+\.\d+\.\d+$/);
});

for (const [file, found] of [
  [
    "Formula/tung.rb",
    () => /^ *tag: "(.*)"$/m.exec(read("Formula/tung.rb"))?.[1],
  ],
  [
    "vscode/package.json",
    () => JSON.parse(read("vscode/package.json")).version,
  ],
  [
    "package-lock.json",
    () => JSON.parse(read("package-lock.json")).packages.vscode.version,
  ],
  ["changelog.md", () => /^## (.*)$/m.exec(read("changelog.md"))?.[1]],
]) {
  test(`${file} nameth the version of tongue/tung.cabal`, () => {
    assert.equal(found(), version);
  });
}
