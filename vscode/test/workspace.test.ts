import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import test, { type TestContext } from "node:test";
import { pathToFileURL } from "node:url";
import { CompilerBridge, emptySyntax } from "../server/checker.ts";
import type { SourceToken } from "../server/syntax.ts";
import { resolveLibraryPaths, WorkspaceIndex } from "../server/workspace.ts";
import { compiler } from "./compiler.ts";

test("library paths keep pinned roots before configured and inherited roots", () => {
  const pinned = path.resolve("pinned");
  const configured = path.resolve("configured");
  const inherited = path.resolve("inherited");
  assert.deepEqual(
    resolveLibraryPaths(
      [pinned],
      [configured, inherited],
      [inherited, pinned].join(path.delimiter),
    ),
    [pinned, configured, inherited],
  );
  assert.deepEqual(resolveLibraryPaths([], [], undefined), []);
});

const fixture = async (context: TestContext, files: Record<string, string>) => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "tung-workspace-"));
  context.after(() => fs.rmSync(root, { recursive: true, force: true }));
  for (const [name, source] of Object.entries(files)) {
    const file = path.join(root, name);
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, source);
  }
  const workspace = new WorkspaceIndex(
    { get: () => undefined, all: () => [] },
    compiler,
  );
  workspace.configure([root]);
  await workspace.ready(true);
  const model = (name = "main.tung") => {
    const found = workspace.model(pathToFileURL(path.join(root, name)).href);
    assert(found, name);
    return found;
  };
  return { root, workspace, model };
};
// the position of a token's first character.
const start = (token: SourceToken | undefined) => {
  assert(token);
  return { line: token.line, character: token.char };
};
test("changing an import retaineth unchanged role snapshots", async () => {
  const requests: [string, number][] = [];
  let imported = "show let old ^ +1";
  const documents = [
    { uri: "main", version: 1, getText: () => "bring dep.tung" },
    { uri: "dep", version: 1, getText: () => imported },
  ];
  const workspace = new WorkspaceIndex(
    {
      get: (uri) => documents.find((document) => document.uri === uri),
      all: () => documents,
    },
    {
      highlight: (source, version) => {
        requests.push([source, version]);
        return { result: Promise.resolve(emptySyntax), cancel() {} };
      },
    },
  );
  await Promise.all([
    workspace.ready(),
    workspace.ready(),
    workspace.syntax("main", documents[0].getText(), 1),
  ]);
  assert.equal(requests.length, 2);
  imported = "show let new ^ +2";
  documents[1].version++;
  workspace.invalidate("dep");
  workspace.invalidateFiles();
  await workspace.ready();
  assert.deepEqual(requests, [
    ["bring dep.tung", 1],
    ["show let old ^ +1", 1],
    [imported, 2],
  ]);
});
test("requirements resolve imported types and declared parameters", async (context) => {
  const {
    root,
    workspace,
    model: getModel,
  } = await fixture(context, {
    "dep.tung": "show type box: * { boxed: box }",
    "main.tung":
      "bring dep.tung class child:[a:*; *] box hath_≍, a hath_≍ {f:[a; a]}",
  });
  const model = getModel();
  const box = model.tokens.find((token) => token.text === "box");
  const resolved = workspace.resolveAt(model.uri, start(box)).definition;
  assert.equal(resolved?.role, "type");
  assert.equal(resolved?.uri, pathToFileURL(path.join(root, "dep.tung")).href);
  const uses = model.tokens.filter((token) => token.text === "a");
  const binder = workspace.resolveAt(model.uri, start(uses.at(-1))).definition;
  assert.equal(binder?.token?.offset, uses[0].offset);
});
test("a requirement's argument that a visible name hath is that name", async (context) => {
  const {
    root,
    workspace,
    model: getModel,
  } = await fixture(context, {
    "dep.tung":
      "show let →:[A:*; B:*; *] ^ [A; B]\nshow class category:[@object:*; ➝:[object; object; *]; *] { identity:[@A:object; A ➝ A] }",
    "main.tung":
      "bring dep.tung\nlet kept:[@: → category; @: ➝ category @object; @A: object; A ➝ A] ^ identity",
  });
  const model = getModel();
  const arrow = model.tokens.find((token) => token.text === "→");
  const global = workspace.resolveAt(model.uri, start(arrow)).definition;
  assert.equal(global?.uri, pathToFileURL(path.join(root, "dep.tung")).href);
  const objects = model.tokens.filter((token) => token.text === "object");
  const input = workspace.resolveAt(
    model.uri,
    start(objects.at(-1)),
  ).definition;
  assert.equal(input?.uri, model.uri);
  assert.equal(input?.token?.offset, objects[0].offset);
});
test("imports expose shown names under explicit and basename aliases", async (context) => {
  const cases = [
    ["default.tung", "data/dep.tung", "", "dep", "type/dep"],
    ["explicit.tung", "data/dep.tung", "d", "d", "dep"],
    ["dotted.tung", "pkg.one/query.tung", "", "query", "pkg"],
  ];
  const { root, workspace, model } = await fixture(context, {
    "data/dep.tung": "show let answer:ℤ ^ +42 let hidden ^ +0",
    "pkg.one/query.tung": "show let answer:ℤ ^ +42 let hidden ^ +0",
    ...Object.fromEntries(
      cases.map(([file, imported, alias, namespace]) => [
        file,
        `bring ${imported}${alias ? ` ${alias}` : ""} yield ${namespace}~answer`,
      ]),
    ),
  });
  for (const [file, imported, , namespace, wrong] of cases) {
    const current = model(file);
    const { visible } = workspace.namesOf(current.uri);
    for (const [name, count] of [
      ["answer", 1],
      ["hidden", 0],
      [`${namespace}~answer`, 1],
      [`${wrong}~answer`, 0],
    ] as const) {
      assert.equal(
        visible.filter(([written]) => written === name).length,
        count,
        `${file} ${name}`,
      );
    }
    assert.equal(
      workspace.importModel(current, imported)?.uri,
      pathToFileURL(path.join(root, imported)).href,
    );
    const labels = new Set(
      workspace
        .completions(current.uri, {
          line: 0,
          character: current.text.length,
        })
        .map(({ label }) => label),
    );
    assert(labels.has(`${namespace}~answer`), file);
    assert(!labels.has(`${wrong}~answer`), file);
  }
});
test("importers bring an open document's unsaved text, and an edit refresheth them", async (context) => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "tung-unsaved-"));
  context.after(() => fs.rmSync(root, { recursive: true, force: true }));
  fs.writeFileSync(path.join(root, "dep.tung"), "show let saved ^ +1");
  fs.writeFileSync(path.join(root, "main.tung"), "bring dep.tung");
  let text = "show let unsaved ^ +2";
  const dep = {
    uri: pathToFileURL(path.join(root, "dep.tung")).href,
    version: 1,
    getText: () => text,
  };
  const workspace = new WorkspaceIndex(
    { get: (uri) => (uri === dep.uri ? dep : undefined), all: () => [dep] },
    compiler,
  );
  workspace.configure([root]);
  const main = pathToFileURL(path.join(root, "main.tung")).href;
  const written = async () => {
    await workspace.ready(true);
    return workspace.namesOf(main).visible.map(([name]) => name);
  };
  const first = await written();
  assert(first.includes("unsaved"));
  assert(!first.includes("saved"));
  text = "show let edited ^ +3";
  dep.version++;
  workspace.invalidate(dep.uri);
  assert((await written()).includes("edited"));
});
test("an ambiguous bare import resolveth to nothing; its qualified names do", async (context) => {
  const { root, workspace, model } = await fixture(context, {
    "left.tung": "show let value ^ +1",
    "right.tung": "show let value ^ +2",
    "main.tung": "bring left.tung bring right.tung let answer ^ left~value",
  });
  const { visible } = workspace.namesOf(model().uri);
  assert(!visible.some(([written]) => written === "value"));
  const qualified = model().tokens.find(({ text }) => text === "left~value");
  const resolved = workspace.resolveAt(
    model().uri,
    start(qualified),
  ).definition;
  assert.equal(resolved?.uri, pathToFileURL(path.join(root, "left.tung")).href);
});
test("library modules do not become an implicit prelude", async (context) => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "tung-often-"));
  context.after(() => fs.rmSync(root, { recursive: true, force: true }));
  const library = path.join(root, "library");
  fs.mkdirSync(library);
  fs.writeFileSync(
    path.join(library, "often.tung"),
    "show let offered ^ +1 let hidden ^ +2",
  );
  const workspace = new WorkspaceIndex(
    { get: () => undefined, all: () => [] },
    compiler,
  );
  workspace.configure([], [library]);
  await workspace.ready();
  const completions = workspace.primitiveCompletions();
  const labels = new Set(completions.map(({ label }) => label));
  assert(!labels.has("offered"));
  assert(!labels.has("hidden"));
  assert(labels.has("ℤ"));
  // the cubical primitives are built in too: `𝕀` and `path` as types, and
  // the operations as functions with help text.
  const roleOf = (name: string) =>
    completions.find(({ label }) => label === name)?.definition;
  assert.equal(roleOf("𝕀")?.role, "type");
  assert.equal(roleOf("path")?.role, "type");
  for (const name of ["coerce", "transport", "compose"]) {
    assert.equal(roleOf(name)?.role, "function");
    assert(roleOf(name)?.documentation);
  }
});
test("library module paths keep their exact file names", async (context) => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "tung-module-paths-"));
  context.after(() => fs.rmSync(root, { recursive: true, force: true }));
  const library = path.join(root, "library");
  fs.mkdirSync(library, { recursive: true });
  fs.writeFileSync(path.join(library, "_foreign.tung"), "show let value ^ +1");
  const main = path.join(root, "main.tung");
  fs.writeFileSync(main, "bring foreign.tung");
  const workspace = new WorkspaceIndex(
    { get: () => undefined, all: () => [] },
    compiler,
  );
  workspace.configure([root], [library]);
  await workspace.ready();
  const model = workspace.model(pathToFileURL(main).href);
  assert(model);
  assert(workspace.modulePaths(model.uri).includes("_foreign.tung"));
  assert(!workspace.modulePaths(model.uri).includes("foreign.tung"));
  assert.equal(workspace.importModel(model, "foreign.tung"), undefined);
});
test("the compiler resolveth brings: exact library paths, ambiguous duplicates, and local files first", async (context) => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "tung-library-roots-"));
  context.after(() => fs.rmSync(root, { recursive: true, force: true }));
  const project = path.join(root, "project");
  const first = path.join(root, "first");
  const second = path.join(root, "second");
  for (const directory of [project, first, second]) fs.mkdirSync(directory);
  const main = path.join(project, "main.tung");
  const module = path.join(first, "extra.tung");
  fs.writeFileSync(main, "bring extra.tung yield extra~value");
  fs.writeFileSync(module, "show let value ^ +1");
  const rooted = new CompilerBridge();
  rooted.configure(compiler.tongue, [first, second], compiler.executablePath);
  context.after(() => rooted.dispose());
  const workspace = new WorkspaceIndex(
    { get: () => undefined, all: () => [] },
    rooted,
  );
  workspace.configure([project], [first, second]);
  const target = async () => {
    workspace.invalidateFiles();
    await workspace.ready(true);
    const model = workspace.model(pathToFileURL(main).href);
    return workspace.importModel(model, "extra.tung")?.uri;
  };
  assert.equal(await target(), pathToFileURL(module).href);
  const model = workspace.model(pathToFileURL(main).href);
  assert(model);
  assert(workspace.modulePaths(model.uri).includes("extra.tung"));
  fs.writeFileSync(path.join(second, "extra.tung"), "show let value ^ +2");
  assert.equal(await target(), undefined);
  fs.writeFileSync(path.join(project, "extra.tung"), "show let value ^ +3");
  assert.equal(
    await target(),
    pathToFileURL(path.join(project, "extra.tung")).href,
  );
});
test("an inherited field resolveth to its parent's member", async (context) => {
  const { root, workspace, model } = await fixture(context, {
    "dep.tung": "show bundle pair: * { left: ℤ, right: ℤ }",
    "main.tung":
      "bring dep.tung\nbundle more: * pair { extra: ℤ }\nlet first: [p: more; ℤ] ^ p.left\nlet half: [p: more; pair] ^ p.pair",
  });
  const dependency = pathToFileURL(path.join(root, "dep.tung")).href;
  const tokens = model().tokens;
  const at = (text: string) =>
    workspace.resolveAt(
      model().uri,
      start(tokens.findLast((token) => token.text === text)),
    ).definition;
  assert.deepEqual(
    [at("left")?.uri, at("left")?.bareName],
    [dependency, "left"],
  );
  assert.equal(at("pair")?.bareName, "more");
});
test("a field resolveth to its bundle's member", async (context) => {
  const { root, workspace, model } = await fixture(context, {
    "dep.tung":
      "show bundle pair: * { left: ℤ, right: ℤ }\nlet sum: [p: pair; ℤ] ^ p.right",
    "main.tung": "bring dep.tung\nlet first: [p: pair; ℤ] ^ p.left",
  });
  const read = model().tokens.find(({ text }) => text === "left");
  const field = workspace.resolveAt(model().uri, start(read)).definition;
  const dependency = pathToFileURL(path.join(root, "dep.tung")).href;
  assert.equal(field?.uri, dependency);
  assert.equal(field?.bareName, "left");
  assert.deepEqual(
    workspace.references(field, false).map(({ uri }) => uri),
    [model().uri],
  );
});
