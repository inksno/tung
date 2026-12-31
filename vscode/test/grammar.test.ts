import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import test from "node:test";
import * as oniguruma from "vscode-oniguruma";
import * as textmate from "vscode-textmate";
import { tokenModifiers, tokenTypes } from "../server/highlight.ts";
const extensionRoot = path.resolve(__dirname, "..", "..");
type Contribution = { id: string; superType?: string };
type Manifest = {
  contributes: {
    configurationDefaults: {
      "[tung]": Record<string, unknown>;
      "editor.semanticTokenColorCustomizations": {
        rules: Record<string, { italic?: boolean }>;
      };
    };
    semanticTokenScopes: { scopes: Record<string, string[]> }[];
    semanticTokenTypes: Contribution[];
    semanticTokenModifiers: Contribution[];
    commands: { command: string; title: string; icon?: string }[];
    menus: Record<string, { command: string; when?: string }[]>;
    configuration: { properties: Record<string, { default: unknown }> };
  };
};
const grammar: { scopeName: string } = JSON.parse(
  fs.readFileSync(
    path.join(extensionRoot, "syntaxes", "tung.tmLanguage.json"),
    "utf8",
  ),
);
const manifest: Manifest = JSON.parse(
  fs.readFileSync(path.join(extensionRoot, "package.json"), "utf8"),
);
const languageConfiguration: { brackets: [string, string][] } = JSON.parse(
  fs.readFileSync(
    path.join(extensionRoot, "language-configuration.json"),
    "utf8",
  ),
);
test("textmate immediately scopeth lexical syntax", async () => {
  const loaded = await loadGrammar();
  for (const [source, name, scope] of [
    [
      "bring class/functor.tung functor",
      "class/functor.tung",
      "string.unquoted.import-path.tung",
    ],
    [
      "bring class/functor.tung functor",
      "functor",
      "entity.name.namespace.tung",
    ],
    ["let value ^ '𝟙\\128512;'", "'𝟙", "string.quoted.single.tung"],
    ["let value ^ `\\128512;", "`\\128512;", "constant.character.tung"],
    ["let value ^ 12.5", "12.5", "constant.numeric.float.tung"],
    ["let value ^ +12", "+12", "constant.numeric.integer.tung"],
    ["let value ^ 12", "12", "constant.numeric.natural.tung"],
    ["# a comment", "#", "comment.line.number-sign.tung"],
    ["/* a comment */", "a comment", "comment.block.tung"],
    ["show let identity:[x:ℤ; ℤ] ^ x", "let", "keyword.declaration.tung"],
    ["show fast echo: 𝟙 effect ^ echo", "fast", "keyword.declaration.tung"],
    ["have R ring", "have", "keyword.declaration.tung"],
    ["match value {x ^ x}", "match", "keyword.control.tung"],
    ["comatch {x ^ 1}", "comatch", "keyword.control.tung"],
    ["show bundle box: * {}", "bundle", "keyword.declaration.tung"],
    ["let proof ^ sorry", "sorry", "keyword.control.tung"],
    ["let gather ^ recur list", "recur", "keyword.control.tung"],
    ["@a:*", "*", "keyword.other.tung"],
    ["@a:*", "@", "keyword.other.tung"],
    [">{cons, value, empty}", ">{", "punctuation.section.braces.begin.tung"],
  ]) {
    const position = source.lastIndexOf(name);
    const token = loaded
      .tokenizeLine(source, textmate.INITIAL)
      .tokens.find(
        ({ startIndex, endIndex }) =>
          startIndex <= position && position < endIndex,
      );
    assert(token?.scopes.includes(scope), `${source}: ${scope}`);
  }
});
test("textmate leaveth name roles to the compiler", async () => {
  const loaded = await loadGrammar();
  let state = textmate.INITIAL;
  for (const source of [
    "show class functor:[f:[*; *]; *] {",
    "  map:[@a:*; @b:*; a f; [a; b]; b f] ^",
    "}",
    "show let void:[@a:*; @f:[*; *]; af:a f; 𝟙 f] ^",
    "  af map {_ ^ only}",
    "show let read:[string path:_path; (string ∨ string) effect] ^",
    "show let join:[string₀ path:_path; string₁ path:_path; _path] ^",
    "x ‥ xs · list~‥",
    "let count:* ^ ℤ",
    "let identity:[@A:*; x:A; A] ^ x",
  ]) {
    const result = loaded.tokenizeLine(source, state);
    state = result.ruleStack;
    assert(
      result.tokens.every(
        ({ startIndex, endIndex, scopes }) =>
          source.slice(startIndex, endIndex) === "*" ||
          !scopes.some(
            (scope) =>
              scope.startsWith("support.type") || scope.startsWith("variable."),
          ),
      ),
      source,
    );
  }
});
test("textmate taketh digits that touch a name character for a name", async () => {
  const loaded = await loadGrammar();
  const source = "let 0<_to_0≤:[a:A; a 0<; a 0≤] ^ proof.0<";
  for (const { scopes } of loaded.tokenizeLine(source, textmate.INITIAL).tokens)
    assert(!scopes.some((scope) => scope.startsWith("constant.numeric")));
});
test("special openers remain paired in language configuration", () => {
  for (const opener of ["{", "<{", ">{"]) {
    assert(
      languageConfiguration.brackets.some(
        ([open, close]) => open === opener && close === "}",
      ),
    );
  }
});
test("manifest mapeth semantic roles to theme scopes", () => {
  const defaults = manifest.contributes.configurationDefaults["[tung]"];
  const scopes = manifest.contributes.semanticTokenScopes[0].scopes;
  const semanticDefaults =
    manifest.contributes.configurationDefaults[
      "editor.semanticTokenColorCustomizations"
    ];
  const semanticTypes = Object.fromEntries(
    manifest.contributes.semanticTokenTypes.map(({ id, superType }) => [
      id,
      superType,
    ]),
  );
  assert.equal(defaults["editor.semanticHighlighting.enabled"], true);
  assert(tokenTypes.includes("class"));
  assert.equal(semanticDefaults.rules["parameter:tung"].italic, false);
  assert.equal(semanticDefaults.rules["type:tung"].italic, false);
  assert.equal(semanticDefaults.rules["class:tung"].italic, false);
  for (const selector of [
    "call.applied:tung",
    "type.applied:tung",
    "class.applied:tung",
    "typeParameter.applied:tung",
    "type.typeFunction:tung",
    "class.typeFunction:tung",
  ]) {
    assert.equal(semanticDefaults.rules[selector].italic, true);
  }
  assert.equal(semanticTypes.call, "variable");
  assert(
    manifest.contributes.semanticTokenModifiers.some(
      ({ id }) => id === "applied",
    ),
  );
  assert(scopes.type.includes("support.type"));
  assert(scopes.keyword.includes("keyword.control"));
  assert(scopes.function.includes("entity.name.function"));
  assert(scopes.namespace.includes("entity.name.namespace"));
  assert(scopes.parameter.includes("variable.parameter"));
  assert.deepEqual(
    scopes.class,
    scopes.type,
    "class names use the theme's type colour",
  );
  assert.deepEqual(
    scopes.call,
    scopes.variable,
    "applied functions use the theme's ordinary variable colour",
  );
  assert.equal(
    scopes.type.some((scope) => scopes.function.includes(scope)),
    false,
  );
  assert.equal(
    scopes.type.some((scope) => scopes.parameter.includes(scope)),
    false,
  );
});
test("manifest exposeth running a tung file from the editor", () => {
  const command = manifest.contributes.commands.find(
    ({ command }) => command === "tung.runFile",
  );
  const title = manifest.contributes.menus["editor/title"].find(
    ({ command }) => command === "tung.runFile",
  );
  assert.equal(command?.title, "Run Tung File");
  assert.equal(command?.icon, "$(play)");
  assert.equal(title?.when, "resourceLangId == tung");
  assert.equal(
    manifest.contributes.configuration.properties["tung.tonguePath"].default,
    "",
  );
  assert.deepEqual(
    manifest.contributes.configuration.properties["tung.libraryPaths"].default,
    [],
  );
  assert.equal(
    manifest.contributes.configuration.properties["tung.executablePath"]
      .default,
    "",
  );
});
test("semantic modifiers use standard lsp names or manifest contributions", () => {
  const standard = new Set([
    "declaration",
    "definition",
    "readonly",
    "static",
    "deprecated",
    "abstract",
    "async",
    "modification",
    "documentation",
    "defaultLibrary",
  ]);
  const contributed = new Set(
    manifest.contributes.semanticTokenModifiers.map(({ id }) => id),
  );
  for (const modifier of tokenModifiers) {
    assert(standard.has(modifier) || contributed.has(modifier), modifier);
  }
});
let loadedGrammar: Promise<textmate.IGrammar> | undefined;
const loadGrammar = () => (loadedGrammar ??= readGrammar());
const readGrammar = async () => {
  const wasm = fs.readFileSync(
    require.resolve("vscode-oniguruma/release/onig.wasm"),
  );
  await oniguruma.loadWASM(
    wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength),
  );
  const registry = new textmate.Registry({
    onigLib: Promise.resolve({
      createOnigScanner: (patterns: string[]) =>
        new oniguruma.OnigScanner(patterns),
      createOnigString: (source: string) => new oniguruma.OnigString(source),
    }),
    loadGrammar: (scopeName) =>
      Promise.resolve(
        scopeName === grammar.scopeName
          ? textmate.parseRawGrammar(
              JSON.stringify(grammar),
              "tung.tmLanguage.json",
            )
          : null,
      ),
  });
  const loaded = await registry.loadGrammar(grammar.scopeName);
  assert(loaded, "the tung grammar loadeth");
  return loaded;
};
