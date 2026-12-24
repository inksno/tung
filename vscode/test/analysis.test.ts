import assert from "node:assert/strict";
import test from "node:test";
import { findDefinition, tokenAtPosition } from "../server/analysis.ts";
import { analyzed } from "./compiler.ts";
test("declaration annotations expose definitions and scoped parameters in incomplete buffers", async () => {
  const source = [
    "show let count:* ^ ℤ",
    "show let identity:[@A:*; x:A; A] ^ x",
    "let hath_+: [x:; y:ℤ; ℤ] ^ x + y",
    "let answer:count ^ +42",
    "let outside ^ x",
  ].join("\n");
  const model = await analyzed(source, "file:///annotations.tung");
  for (const [name, role] of [
    ["count", "type"],
    ["identity", "function"],
    ["hath_+", "function"],
    ["answer", "variable"],
  ]) {
    assert(
      model.definitions.some(
        (definition) => definition.name === name && definition.role === role,
      ),
      name,
    );
  }
  const occurrences = model.tokens.filter(({ text }) => text === "x");
  assert.equal(
    findDefinition(model, occurrences[1])?.token.offset,
    occurrences[0].offset,
  );
  assert.equal(
    findDefinition(model, occurrences[3])?.token.offset,
    occurrences[2].offset,
  );
  assert.equal(findDefinition(model, occurrences.at(-1)), undefined);
  const y = model.tokens.filter(({ text }) => text === "y");
  assert.equal(findDefinition(model, y.at(-1))?.token.offset, y[0].offset);
});
test("analysis recordeth shown owners, members, parameters, and imports", async () => {
  const source =
    "bring often.tung show class order_partial:[a:*; *] a hath_≍ { ≤:[a; a; 𝟚] } let <: [a:; b:;] ^ a ≤ b";
  const model = await analyzed(source, "file:///model.tung");
  assert.deepEqual(
    model.imports.map(({ path }) => path),
    ["often.tung"],
  );
  assert(
    model.definitions.some(
      ({ name, role, exported }) =>
        name === "order_partial" && role === "class" && exported,
    ),
  );
  assert(
    model.definitions.some(
      ({ name, role, exported, containerName }) =>
        name === "≤" &&
        role === "method" &&
        exported &&
        containerName === "order_partial",
    ),
  );
  assert(
    model.definitions.some(
      ({ name, role, local }) => name === "a" && role === "parameter" && local,
    ),
  );
});
test("class parameters resolve inside the braced body", async () => {
  const source = "class hath_+:[a:*; *] { +:[a; a; a] } let outside ^ a";
  const model = await analyzed(source, "file:///class.tung");
  const occurrences = model.tokens.filter(({ text }) => text === "a");
  const inside = findDefinition(model, occurrences[1], occurrences[1].offset);
  assert.equal(inside?.role, "typeParameter");
  assert.equal(inside?.token.offset, occurrences[0].offset);
  assert.equal(findDefinition(model, occurrences.at(-1)), undefined);
});
test("instance parameters resolve in requirements, the head, and members", async () => {
  const source = [
    "bizen:[@a:*; @:a parent; [a; a] identity] {",
    "  f identity ^ (let inner:[x:a; a] ^ x yield inner)",
    "}",
    "let outside ^ a",
  ].join("\n");
  const model = await analyzed(source, "file:///instance.tung");
  const occurrences = model.tokens.filter(({ text }) => text === "a");
  for (const token of occurrences.slice(1, -1)) {
    const definition = findDefinition(model, token);
    assert.equal(definition?.role, "typeParameter");
    assert.equal(definition?.token.offset, occurrences[0].offset);
  }
  assert.equal(findDefinition(model, occurrences.at(-1)), undefined);
  assert.deepEqual(
    model.instances.map(({ className }) => className),
    ["identity"],
  );
  assert.equal(
    model.definitions.find(({ name }) => name === "identity")?.role,
    "method",
  );
  assert.equal(
    model.definitions.find(({ name }) => name === "inner")?.role,
    "function",
  );
});
test("instances without parameter brackets retain their class and members", async () => {
  const model = await analyzed(
    "bizen:[ℤ; ℤ] ring { f - g x ^ (x f) - (x g) }",
    "file:///instance.tung",
  );
  assert.deepEqual(
    model.instances.map(({ className }) => className),
    ["ring"],
  );
  assert.equal(
    model.definitions.find(({ name }) => name === "-")?.role,
    "method",
  );
});
test("requirement parameters respect nested types and owner scope", async () => {
  const source =
    "class child:[a:*; b:*; *] [a; b] parent { f:[@:a hath_≍; a; b] }";
  const model = await analyzed(source);
  for (const name of ["a", "b"]) {
    const uses = model.tokens.filter((token) => token.text === name);
    const binders = model.definitions.filter(
      (definition) => definition.name === name,
    );
    assert.equal(binders.length, 1);
    for (const token of uses)
      assert.equal(findDefinition(model, token)?.token.offset, uses[0].offset);
  }
});
test("an import's range covereth its path, not its alias", async () => {
  const imports = [
    ["_foreign.tung", ""],
    ["algebra/arithmetic/field.tung", ""],
    ["collection/list.tung", "items"],
    ["pkg.one/query.tung", ""],
  ];
  const source = imports
    .map(([path, alias]) => `bring ${path}${alias ? ` ${alias}` : ""}`)
    .join("\n");
  const model = await analyzed(source, "file:///imports.tung");
  assert.deepEqual(
    model.imports.map(({ path, range }) => [path, range]),
    imports.map(([path], line) => [
      path,
      {
        start: { line, character: "bring ".length },
        end: { line, character: "bring ".length + path.length },
      },
    ]),
  );
});
test("analysis attacheth doc comments to following shown declarations", async () => {
  const source = [
    "## identity value.",
    "show let identity:[@a:*; @:a hath_≍; x: a; a] ^ x",
    "",
    "/**",
    " * boxed data.",
    " */",
    "show type box: [a:*; *] { box: [a; a box] }",
  ].join("\n");
  const model = await analyzed(source, "file:///docs.tung");
  assert.equal(
    model.definitions.find(({ name }) => name === "identity")?.documentation,
    "identity value.",
  );
  assert.equal(
    model.definitions.find(
      ({ name, role }) => name === "box" && role === "type",
    )?.documentation,
    "boxed data.",
  );
});
test("a constructor, a field, and a bizen's row keep their own docs", async () => {
  const source = [
    "type bit: * {",
    "  ## a low bit.",
    "  low: bit",
    "}",
    "record point: * {",
    "  ## how far.",
    "  far: ℤ",
    "}",
    "## negation of a bit.",
    "bizen: bit hath_- {",
    "  ## the other bit.",
    "  (a box) - ^ a",
    "}",
  ].join("\n");
  const model = await analyzed(source, "file:///member.tung");
  const found = (name: string) => {
    const definition = model.definitions.find((item) => item.name === name);
    return [definition?.role, definition?.documentation, definition?.detail];
  };
  assert.deepEqual(found("low"), ["enumMember", "a low bit.", "low: bit"]);
  assert.deepEqual(found("far"), ["property", "how far.", "far: ℤ"]);
  assert.deepEqual(found("-"), ["method", "the other bit.", "(a box) -"]);
});
test("local resolution preferreth the narrowest binder scope", async () => {
  const source = "let keep:[x: ℤ; ℤ] ^ match x { x ^ x }";
  const model = await analyzed(source, "file:///scope.tung");
  const occurrences = model.tokens.filter(({ text }) => text === "x");
  const definition = findDefinition(model, occurrences.at(-1));
  assert.equal(definition?.role, "parameter");
  assert.equal(definition?.token.offset, occurrences.at(-2)?.offset);
});
test("an unfinished lambda scopeth its binders to the end of the buffer", async () => {
  const source = "let choose ^ { left, right ^ right";
  const model = await analyzed(source, "file:///incomplete_pattern.tung");
  const occurrences = model.tokens.filter(({ text }) => text === "right");
  const definition = findDefinition(model, occurrences.at(-1));
  assert.equal(definition?.token.offset, occurrences[0].offset);
  assert.equal(definition?.scopeEnd, source.length);
});
test("an unmatched inner delimiter doth not leak a pattern scope", async () => {
  const source = "let choose ^ ({ left, right ^ right ) let outside ^ right";
  const model = await analyzed(source, "file:///recovered_pattern.tung");
  const occurrences = model.tokens.filter(({ text }) => text === "right");
  const innerDefinition = findDefinition(model, occurrences[1]);
  assert.equal(innerDefinition?.token.offset, occurrences[0].offset);
  // the row's scope endeth with its body, before the stray `)`.
  assert.equal(innerDefinition?.scopeEnd, occurrences[1].endOffset);
  assert.equal(findDefinition(model, occurrences[2]), undefined);
});
test("token lookup excludeth the character after a token", async () => {
  const model = await analyzed("let answer ^ +42", "file:///token.tung");
  assert.equal(
    tokenAtPosition(model, { line: 0, character: 4 })?.text,
    "answer",
  );
  assert.equal(tokenAtPosition(model, { line: 0, character: 10 }), undefined);
});
test("a later slot seeth an earlier one, and a block's let stayeth in its block", async () => {
  const source = "let f: [n: ℕ; x: n fan; ℕ] ^ (let k ^ n yield k)\nlet g ^ k";
  const model = await analyzed(source, "file:///scopes.tung");
  const named = (text: string) =>
    model.tokens.filter((token) => token.text === text);
  const [binder, inSlot] = named("n");
  assert.equal(findDefinition(model, inSlot)?.token.offset, binder.offset);
  const [local, inBody, outside] = named("k");
  assert.equal(findDefinition(model, inBody)?.token.offset, local.offset);
  assert.equal(findDefinition(model, outside), undefined);
});
test("a requirement's argument bindeth an input only when nothing else bindeth it", async () => {
  const source =
    "let twice:[@: ➝ category @object; @A: object; f: A ➝ A; A ➝ A] ^ f\nlet once:[@➝: [*; *; *]; @: ➝ category; [*; *; *]] ^ ➝";
  const model = await analyzed(source, "file:///inputs.tung");
  const named = (text: string) =>
    model.tokens.filter((token) => token.text === text);
  const objects = named("object");
  for (const use of objects.slice(1))
    assert.equal(findDefinition(model, use)?.token.offset, objects[0].offset);
  const morphisms = named("➝");
  for (const use of morphisms.slice(1, 3))
    assert.equal(findDefinition(model, use)?.token.offset, morphisms[0].offset);
  // a written slot of the name winneth over the requirement's argument.
  const [written, inRequirement, inBody] = morphisms.slice(3);
  assert.equal(
    findDefinition(model, inRequirement)?.token.offset,
    written.offset,
  );
  assert.equal(findDefinition(model, inBody)?.token.offset, written.offset);
  assert.equal(
    model.definitions.some((definition) => definition.bareName === "object"),
    false,
  );
});
