import assert from "node:assert/strict";
import * as childProcess from "node:child_process";
import { once } from "node:events";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import test, { type TestContext } from "node:test";
import { pathToFileURL } from "node:url";
import {
  createMessageConnection,
  type MessageConnection,
  StreamMessageReader,
  StreamMessageWriter,
} from "vscode-jsonrpc/node";
import type {
  CompletionItem,
  Diagnostic,
  DocumentLink,
  DocumentSymbol,
  FoldingRange,
  Location,
  Position,
  PublishDiagnosticsParams,
  WorkspaceSymbol,
} from "vscode-languageserver/node";
// lsp results are deliberately heterogeneous in this integration harness.
// deno-lint-ignore no-explicit-any
type LspTestResult = any;
const tempRoot = (context: TestContext, prefix: string) => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), prefix));
  context.after(() => fs.rmSync(root, { recursive: true, force: true }));
  return root;
};
const startServer = async (
  context: TestContext,
  root: string,
  {
    executablePath = process.env.TUNG_EXECUTABLE,
    capabilities = {},
    clearLibraryPath = true,
  }: {
    executablePath?: string;
    capabilities?: object;
    clearLibraryPath?: boolean;
  } = {},
) => {
  const server = childProcess.spawn(
    process.execPath,
    [path.join(__dirname, "..", "server", "main.js"), "--stdio"],
    {
      stdio: ["pipe", "pipe", "pipe"],
      env: clearLibraryPath ? { ...process.env, TUNG_PATH: "" } : process.env,
    },
  );
  context.after(() => server.kill());
  let stderr = "";
  server.stderr.on("data", (chunk) => (stderr += chunk));
  const connection = createMessageConnection(
    new StreamMessageReader(server.stdout),
    new StreamMessageWriter(server.stdin),
  );
  context.after(() => connection.dispose());
  const semanticRefresh = requestQueue(
    connection,
    "workspace/semanticTokens/refresh",
  );
  connection.listen();
  const rootUri = pathToFileURL(root).href;
  const initialized = await connection.sendRequest<LspTestResult>(
    "initialize",
    {
      processId: process.pid,
      rootUri,
      workspaceFolders: [{ uri: rootUri, name: "fixture" }],
      initializationOptions: { executablePath },
      capabilities,
    },
  );
  connection.sendNotification("initialized", {});
  const request = (method: string, params?: object) =>
    connection.sendRequest<LspTestResult>(method, params);
  const shutdown = async () => {
    await connection.sendRequest("shutdown");
    connection.sendNotification("exit");
    await once(server, "exit");
    connection.dispose();
    return stderr;
  };
  return { connection, request, initialized, semanticRefresh, shutdown };
};
test("server implementeth the editor workflow over stdio", async (context) => {
  const root = tempRoot(context, "tung-lsp-");
  const depPath = path.join(root, "dep.tung");
  const mainPath = path.join(root, "main.tung");
  const depText =
    "show type tally: * { zero: tally }\nshow type truth: * { yea: truth, nay: truth }\nshow type parcel: [a:*; *] { wrap: [a; a parcel] }\nshow let identity:[x: ℤ; ℤ] ^ x\nshow let answer:ℤ ^ +42\nshow class hath_convert:[a:*; *] { convert:[a; a] }\n";
  const mainText =
    "bring dep.tung\nlet value:ℤ ^ answer\nlet count:tally ^ zero\nlet ratio:float ^ 1.5\nlet truth_to_string:[truth; string] ^ { yea ^ 'yea', nay ^ 'nay' }\nlet shipment:ℤ parcel ^ +1 wrap\nlet hath_≍:ℤ ^ +1 identity # \"unicode 𝟙\\n\"\nlet select:[left: ℤ; middle: ℤ; right: ℤ; ℤ] ^ middle\nlet picker: [ℤ; ℤ; ℤ; ℤ] ^ { first, second, third ^ second }\nbizen:ℤ hath_convert { x convert ^ x }\nshow type _box: [a:*; *] {\n  box: [a; a _box]\n}\n";
  fs.writeFileSync(depPath, depText);
  fs.writeFileSync(mainPath, mainText);
  const depUri = pathToFileURL(depPath).href;
  const mainUri = pathToFileURL(mainPath).href;
  const { connection, request, initialized, semanticRefresh, shutdown } =
    await startServer(context, root, {
      capabilities: { workspace: { semanticTokens: { refreshSupport: true } } },
    });
  const capabilities = initialized.capabilities;
  assert.equal(capabilities.textDocumentSync.change, 2);
  for (const capability of [
    "hoverProvider",
    "definitionProvider",
    "declarationProvider",
    "implementationProvider",
    "referencesProvider",
    "documentSymbolProvider",
    "workspaceSymbolProvider",
    "foldingRangeProvider",
    "documentFormattingProvider",
  ]) {
    assert.equal(capabilities[capability], true, capability);
  }
  assert.equal(capabilities.semanticTokensProvider.full, true);
  assert.equal(capabilities.semanticTokensProvider.range, true);
  const cleanDepDiagnostics = nextDiagnostics(connection, depUri);
  connection.sendNotification("textDocument/didOpen", {
    textDocument: {
      uri: depUri,
      languageId: "tung",
      version: 1,
      text: depText,
    },
  });
  assert.deepEqual((await cleanDepDiagnostics).diagnostics, []);
  const cleanDiagnostics = nextDiagnostics(connection, mainUri);
  connection.sendNotification("textDocument/didOpen", {
    textDocument: {
      uri: mainUri,
      languageId: "tung",
      version: 1,
      text: mainText,
    },
  });
  assert.deepEqual((await cleanDiagnostics).diagnostics, []);
  const proof = await request("tung/checkProof", {
    textDocument: { uri: mainUri },
    position: positionOf(mainText, "answer"),
    allowedAxioms: [],
  });
  assert.equal(proof.kind, "proof");
  assert.equal(proof.audit.name, "value");
  assert.equal(proof.verified, true);
  assert.match(proof.report, /name: value\ntype: ℤ/);
  const selectedProof = await request("tung/checkProof", {
    textDocument: { uri: mainUri },
    name: "answer",
    allowedAxioms: [],
  });
  assert.equal(selectedProof.audit.name, "answer");
  assert.equal(selectedProof.verified, true);
  const staleDiskGuard = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) => diagnostics.length > 0,
  );
  const changedHighlight = semanticRefresh.next();
  connection.sendNotification("textDocument/didChange", {
    textDocument: { uri: depUri, version: 2 },
    contentChanges: [
      {
        text: depText.replace("answer:ℤ ^ +42", "answer:string ^ 'changed'"),
      },
    ],
  });
  await changedHighlight;
  assert.match(
    messageText((await staleDiskGuard).diagnostics[0]),
    /^type error:/,
  );
  const restoredImport = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) => diagnostics.length === 0,
  );
  const restoredHighlight = semanticRefresh.next();
  connection.sendNotification("textDocument/didChange", {
    textDocument: { uri: depUri, version: 3 },
    contentChanges: [{ text: depText }],
  });
  await restoredHighlight;
  assert.deepEqual((await restoredImport).diagnostics, []);
  connection.sendNotification("textDocument/didSave", {
    textDocument: { uri: depUri },
    text: depText,
  });
  const semantic = await request("textDocument/semanticTokens/full", {
    textDocument: { uri: mainUri },
  });
  assert(semantic.data.length > 0);
  const semanticAt = decodedSemanticTokens(
    semantic.data,
    capabilities.semanticTokensProvider.legend.tokenTypes,
  );
  for (const typeName of ["ℤ", "float", "tally", "parcel"]) {
    assert.equal(
      semanticAt.get(positionKey(positionOf(mainText, typeName))),
      "type",
      typeName,
    );
  }
  assert.equal(
    semanticAt.get(positionKey(positionOf(mainText, "identity"))),
    "call",
  );
  assert.equal(
    semanticAt.get(positionKey(positionOf(mainText, "answer"))),
    undefined,
  );
  for (const name of ["yea", "nay"]) {
    assert.equal(
      semanticAt.get(positionKey(positionOf(mainText, name))),
      "enumMember",
      name,
    );
  }
  assert.notEqual(
    semanticAt.get(positionKey(positionOf(mainText, "tally"))),
    semanticAt.get(positionKey(positionOf(mainText, "identity"))),
  );
  assert.equal(
    semanticAt.get(positionKey(positionOf(mainText, "convert", 1))),
    "call",
  );
  for (const name of ["left", "middle", "right"]) {
    assert.equal(
      semanticAt.get(positionKey(positionOf(mainText, name))),
      undefined,
      name,
    );
  }
  for (const name of ["first", "second", "third"]) {
    assert.equal(
      semanticAt.get(positionKey(positionOf(mainText, name))),
      "parameter",
      name,
    );
  }
  assert.equal(
    semanticAt.get(positionKey(positionOf(mainText, "middle", 1))),
    undefined,
  );
  assert.equal(
    semanticAt.get(positionKey(positionOf(mainText, "second", 1))),
    undefined,
  );
  for (
    let character = "bring ".length;
    character < "bring dep.tung".length;
    character += 1
  ) {
    assert.equal(semanticAt.has(positionKey({ line: 0, character })), false);
  }
  const rangedSemantic = await request("textDocument/semanticTokens/range", {
    textDocument: { uri: mainUri },
    range: { start: { line: 1, character: 0 }, end: { line: 2, character: 0 } },
  });
  assert(rangedSemantic.data.length > 0);
  const moduleCompletion = await request("textDocument/completion", {
    textDocument: { uri: mainUri },
    position: { line: 0, character: 10 },
  });
  assert(
    moduleCompletion.some(({ label }: CompletionItem) => label === "dep.tung"),
  );
  // an unfinished bring hath no parsed path; its keyword still offereth paths.
  const draftUri = pathToFileURL(path.join(root, "draft.tung")).href;
  connection.sendNotification("textDocument/didOpen", {
    textDocument: {
      uri: draftUri,
      languageId: "tung",
      version: 1,
      text: "bring ",
    },
  });
  const draftCompletion = await request("textDocument/completion", {
    textDocument: { uri: draftUri },
    position: { line: 0, character: "bring ".length },
  });
  assert(
    draftCompletion.some(({ label }: CompletionItem) => label === "dep.tung"),
  );
  connection.sendNotification("textDocument/didClose", {
    textDocument: { uri: draftUri },
  });
  // a crlf line break is two utf-16 units before the completed prefix.
  const crlfUri = pathToFileURL(path.join(root, "crlf.tung")).href;
  const crlfLast = "let gamma ^ alp";
  connection.sendNotification("textDocument/didOpen", {
    textDocument: {
      uri: crlfUri,
      languageId: "tung",
      version: 1,
      text: `let alpha ^ +1\r\nlet also ^ +2\r\n${crlfLast}`,
    },
  });
  const crlfLabels = (
    await request("textDocument/completion", {
      textDocument: { uri: crlfUri },
      position: { line: 2, character: crlfLast.length },
    })
  ).map(({ label }: CompletionItem) => label);
  assert(crlfLabels.includes("alpha"));
  assert(!crlfLabels.includes("also"));
  connection.sendNotification("textDocument/didClose", {
    textDocument: { uri: crlfUri },
  });
  const answerPosition = positionOf(mainText, "answer");
  const identityPosition = positionOf(mainText, "identity");
  const completion = await request("textDocument/completion", {
    textDocument: { uri: mainUri },
    position: answerPosition,
  });
  const labels = completion.map(({ label }: CompletionItem) => label);
  assert(labels.includes("answer"));
  assert(labels.includes("dep~answer"));
  const definition = await request("textDocument/definition", {
    textDocument: { uri: mainUri },
    position: answerPosition,
  });
  assert.equal(definition.uri, depUri);
  const hover = await request("textDocument/hover", {
    textDocument: { uri: mainUri },
    position: answerPosition,
  });
  assert.match(hover.contents.value, /let answer:ℤ/);
  assert.match(hover.contents.value, /inferred type/);
  const references = await request("textDocument/references", {
    textDocument: { uri: mainUri },
    position: answerPosition,
    context: { includeDeclaration: true },
  });
  assert.deepEqual(
    new Set(references.map(({ uri }: Location) => uri)),
    new Set([depUri, mainUri]),
  );
  const rename = await request("textDocument/rename", {
    textDocument: { uri: mainUri },
    position: answerPosition,
    newName: "result",
  });
  assert.equal(rename.changes[depUri][0].newText, "result");
  assert.equal(rename.changes[mainUri][0].newText, "result");
  for (const newName of ["not a name", "*"]) {
    await assert.rejects(
      request("textDocument/rename", {
        textDocument: { uri: mainUri },
        position: answerPosition,
        newName,
      }),
      /invalid tung name/,
    );
  }
  const primitiveRename = await request("textDocument/prepareRename", {
    textDocument: { uri: mainUri },
    position: positionOf(mainText, "ℤ"),
  });
  assert.equal(primitiveRename, null);
  // a built-in type hath no declaration: its references are where it is written.
  const primitiveReferences = await request("textDocument/references", {
    textDocument: { uri: mainUri },
    position: positionOf(mainText, "ℤ"),
    context: { includeDeclaration: true },
  });
  assert.deepEqual(
    new Set(primitiveReferences.map(({ uri }: Location) => uri)),
    new Set([depUri, mainUri]),
  );
  assert(primitiveReferences.every(({ range }: Location) => range));
  const primitiveHover = await request("textDocument/hover", {
    textDocument: { uri: mainUri },
    position: positionOf(mainText, "ℤ"),
  });
  assert.match(primitiveHover.contents.value, /built-in · type/);
  const symbols = await request("textDocument/documentSymbol", {
    textDocument: { uri: mainUri },
  });
  const symbolNames = symbols.map(({ name }: DocumentSymbol) => name);
  assert(symbolNames.includes("value"));
  assert(symbolNames.includes("_box"));
  const workspaceSymbols = await request("workspace/symbol", {
    query: "answer",
  });
  assert(
    workspaceSymbols.some(
      ({ location }: WorkspaceSymbol) =>
        "range" in location && location.uri === depUri,
    ),
  );
  const convertPosition = positionOf(mainText, "convert");
  const implementations = await request("textDocument/implementation", {
    textDocument: { uri: mainUri },
    position: convertPosition,
  });
  assert(implementations.some(({ uri }: Location) => uri === mainUri));
  const links = await request("textDocument/documentLink", {
    textDocument: { uri: mainUri },
  });
  assert.deepEqual(
    links.map(({ target }: DocumentLink) => target),
    [depUri],
  );
  const folds = await request("textDocument/foldingRange", {
    textDocument: { uri: mainUri },
  });
  assert(
    folds.some(
      ({ startLine }: FoldingRange) =>
        startLine === positionOf(mainText, "show").line,
    ),
  );
  const selections = await request("textDocument/selectionRange", {
    textDocument: { uri: mainUri },
    positions: [positionOf(mainText, "box", 1)],
  });
  assert(selections[0].parent);
  const signature = await request("textDocument/signatureHelp", {
    textDocument: { uri: mainUri },
    position: {
      line: identityPosition.line,
      character: identityPosition.character + "identity".length,
    },
  });
  assert.match(signature.signatures[0].label, /identity/);
  const formatted = await request("textDocument/formatting", {
    textDocument: { uri: mainUri },
    options: { tabSize: 2, insertSpaces: true },
  });
  assert.match(
    formatted[0].newText,
    /show type _box: \[a: \*; \*\] \{ box: \[a; a _box\] \}/,
  );
  assert.equal(
    capabilities.documentRangeFormattingProvider,
    undefined,
    "a canonical tidy form hath no range of its own",
  );
  connection.sendNotification("textDocument/didClose", {
    textDocument: { uri: depUri },
  });
  const importedSource = depText.replace(
    "answer:ℤ ^ +42",
    "answer:ℤ ^ 'wrong'",
  );
  const importedDiagnostics = nextDiagnostics(
    connection,
    depUri,
    ({ diagnostics }) => diagnostics.length > 0,
  );
  fs.writeFileSync(depPath, importedSource);
  connection.sendNotification("workspace/didChangeWatchedFiles", {
    changes: [{ uri: depUri, type: 2 }],
  });
  const importedResult = await importedDiagnostics;
  assert.match(messageText(importedResult.diagnostics[0]), /^type error:/);
  assert.deepEqual(
    importedResult.diagnostics[0].range.start,
    positionOf(importedSource, "'wrong'"),
  );
  const clearedImportedDiagnostics = nextDiagnostics(
    connection,
    depUri,
    ({ diagnostics }) => diagnostics.length === 0,
  );
  fs.writeFileSync(depPath, depText);
  connection.sendNotification("workspace/didChangeWatchedFiles", {
    changes: [{ uri: depUri, type: 2 }],
  });
  assert.deepEqual((await clearedImportedDiagnostics).diagnostics, []);
  const badDiagnostics = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) => diagnostics.length > 0,
  );
  const badText = mainText.replace(
    "let value:ℤ ^ answer",
    "let value:string ^ answer",
  );
  connection.sendNotification("textDocument/didChange", {
    textDocument: { uri: mainUri, version: 2 },
    contentChanges: [{ text: badText }],
  });
  const badResult = await badDiagnostics;
  assert.match(messageText(badResult.diagnostics[0]), /^type error:/);
  assert.deepEqual(
    badResult.diagnostics[0].range.start,
    positionOf(badText, "answer"),
  );
  const completeUse = "bring dep.tung";
  const useDiagnostics = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) => diagnostics.length === 0,
  );
  connection.sendNotification("textDocument/didChange", {
    textDocument: { uri: mainUri, version: 3 },
    contentChanges: [{ text: completeUse }],
  });
  assert.deepEqual((await useDiagnostics).diagnostics, []);
  const fadedText =
    "bring dep.tung\nlet unused:truth ^ yea\nbring dep.tung again";
  const fadedDiagnostics = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) => diagnostics.length === 2,
    true,
  );
  connection.sendNotification("textDocument/didChange", {
    textDocument: { uri: mainUri, version: 4 },
    contentChanges: [{ text: fadedText }],
  });
  assert.deepEqual(
    (await fadedDiagnostics).diagnostics.map(
      ({ message, severity, tags, range }) => ({
        message,
        severity,
        tags,
        start: range.start,
      }),
    ),
    [
      ["unused name 'unused'", "unused"],
      ["unused bring 'dep.tung'", "bring dep.tung again"],
    ].map(([message, text]) => ({
      message,
      severity: 4,
      tags: [1],
      start: positionOf(fadedText, text),
    })),
  );
  const holeText = "let twice:[x:ℤ; ℤ] ^ sorry";
  const holeDiagnostics = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) => diagnostics.length > 0,
  );
  connection.sendNotification("textDocument/didChange", {
    textDocument: { uri: mainUri, version: 5 },
    contentChanges: [{ text: holeText }],
  });
  const [goal] = (await holeDiagnostics).diagnostics;
  assert.equal(goal.severity, 3);
  assert.equal(goal.message, "goal: ℤ\n  x: ℤ");
  assert.deepEqual(goal.range.start, positionOf(holeText, "sorry"));
  const goalHover = await request("textDocument/hover", {
    textDocument: { uri: mainUri },
    position: positionOf(holeText, "sorry"),
  });
  assert.match(goalHover.contents.value, /goal: ℤ\n {2}x: ℤ/);
  const unfinishedProof = await request("tung/checkProof", {
    textDocument: { uri: mainUri },
    position: positionOf(holeText, "sorry"),
  });
  assert.equal(unfinishedProof.kind, "proof");
  assert.equal(unfinishedProof.audit.name, "twice");
  assert.equal(unfinishedProof.verified, false);
  assert.match(unfinishedProof.report, /unfinished proof: sorry/);
  let version = 5;
  for (const [kind, text] of [
    ["type", `let broken:ℤ ^ 'wrong'\n${holeText}`],
    ["parse", `${holeText}\nlet broken:ℤ ^`],
  ]) {
    const recoveredDiagnostics = nextDiagnostics(
      connection,
      mainUri,
      ({ diagnostics }) => diagnostics.length === 2,
    );
    connection.sendNotification("textDocument/didChange", {
      textDocument: { uri: mainUri, version: ++version },
      contentChanges: [{ text }],
    });
    const [error, recoveredGoal] = (await recoveredDiagnostics).diagnostics;
    assert.equal(error.severity, 1);
    assert.match(messageText(error), new RegExp(`^${kind} error:`));
    assert.equal(recoveredGoal.severity, 3);
    assert.equal(recoveredGoal.message, goal.message);
    assert.deepEqual(recoveredGoal.range.start, positionOf(text, "sorry"));
    const recoveredHover = await request("textDocument/hover", {
      textDocument: { uri: mainUri },
      position: positionOf(text, "sorry"),
    });
    assert.match(recoveredHover.contents.value, /goal: ℤ\n {2}x: ℤ/);
    const rejectedProof = await request("tung/checkProof", {
      textDocument: { uri: mainUri },
      name: "twice",
    });
    assert.equal(rejectedProof.kind, "error");
  }
  const importedGoalText = `bring dep.tung\n${holeText}`;
  const importErrorWithGoal = nextDiagnostics(
    connection,
    depUri,
    ({ diagnostics }) =>
      diagnostics.some(({ severity }: Diagnostic) => severity === 1),
  );
  const rootGoalWithImportError = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) =>
      diagnostics.length === 1 && diagnostics[0].severity === 3,
  );
  fs.writeFileSync(depPath, importedSource);
  connection.sendNotification("workspace/didChangeWatchedFiles", {
    changes: [{ uri: depUri, type: 2 }],
  });
  connection.sendNotification("textDocument/didChange", {
    textDocument: { uri: mainUri, version: ++version },
    contentChanges: [{ text: importedGoalText }],
  });
  assert.deepEqual(
    (await importErrorWithGoal).diagnostics[0].range.start,
    positionOf(importedSource, "'wrong'"),
  );
  const [importIndependentGoal] = (await rootGoalWithImportError).diagnostics;
  assert.equal(importIndependentGoal.message, goal.message);
  assert.deepEqual(
    importIndependentGoal.range.start,
    positionOf(importedGoalText, "sorry"),
  );
  const clearedRootGoals = nextDiagnostics(
    connection,
    mainUri,
    ({ diagnostics }) => diagnostics.length === 0,
  );
  const clearedImportError = nextDiagnostics(
    connection,
    depUri,
    ({ diagnostics }) => diagnostics.length === 0,
  );
  connection.sendNotification("textDocument/didClose", {
    textDocument: { uri: mainUri },
  });
  await Promise.all([clearedRootGoals, clearedImportError]);
  assert.equal(await shutdown(), "");
});
test(
  "proof reports are discarded when an unsaved import changeth during checking",
  { timeout: 10000 },
  async (context) => {
    const root = tempRoot(context, "tung-proof-lsp-");
    const marker = path.join(root, "started");
    const release = path.join(root, "release");
    const executable = path.join(root, "tung");
    fs.writeFileSync(
      executable,
      `#!${process.execPath}
if (process.argv.includes("--library-paths")) process.exit(0);
const fs = require("node:fs");
require("node:readline").createInterface({input:process.stdin}).on("line", line => {
  const request = JSON.parse(line);
  const reply = result => process.stdout.write(JSON.stringify({protocol:1,id:request.id,version:request.version,result}) + "\\n");
  if (request.command === "highlight") {
    const tokens = [...request.source.matchAll(/\\S+/g)].map(match => [match.index, match.index + match[0].length, "name"]);
    const imports = [...request.source.matchAll(/bring (\\S+)/g)].map(match => ({path:match[1], alias:null, start:match.index + 6, end:match.index + 6 + match[1].length}));
    reply({kind:"highlight",roles:[],tokens,declarations:[],imports,scopes:[]});
  }
  if (request.command === "names") {
    const files = Object.fromEntries([...request.source.matchAll(/bring (\\S+)/g)].map(match => [match[1], fs.realpathSync(require("node:path").join(require("node:path").dirname(request.path), match[1]))]));
    reply({kind:"names",files,resolved:[],visible:[]});
  }
  if (request.command === "check") reply({kind:"check",diagnostics:[]});
  if (request.command === "proof") {
    fs.writeFileSync(${JSON.stringify(marker)}, "");
    const timer = setInterval(() => {
      if (!fs.existsSync(${JSON.stringify(release)})) return;
      clearInterval(timer);
      reply({kind:"proof",audit:{name:"proved",type:"ℤ",dependencies:[]},verified:true,message:"name ok",report:"name ok\\n"});
    }, 5);
  }
});
`,
    );
    fs.chmodSync(executable, 0o755);
    const uri = pathToFileURL(path.join(root, "main.tung")).href;
    const depUri = pathToFileURL(path.join(root, "dep.tung")).href;
    fs.writeFileSync(path.join(root, "dep.tung"), "show let exported:ℤ ^ +1");
    const { connection, request, shutdown } = await startServer(context, root, {
      executablePath: executable,
      clearLibraryPath: false,
    });
    for (const [documentUri, text] of [
      [depUri, "show let exported:ℤ ^ +1"],
      [uri, "bring dep.tung\nlet proved:ℤ ^ exported"],
    ]) {
      connection.sendNotification("textDocument/didOpen", {
        textDocument: {
          uri: documentUri,
          languageId: "tung",
          version: 1,
          text,
        },
      });
    }
    const watcher = fs.watch(root);
    context.after(() => watcher.close());
    const started = once(watcher, "change");
    const proof = request("tung/checkProof", {
      textDocument: { uri },
      name: "proved",
    });
    await started;
    assert.equal(fs.existsSync(marker), true);
    connection.sendNotification("textDocument/didChange", {
      textDocument: { uri: depUri, version: 2 },
      contentChanges: [{ text: "show let exported:ℤ ^ +2" }],
    });
    await request("textDocument/documentSymbol", {
      textDocument: { uri: depUri },
    });
    fs.writeFileSync(release, "");
    assert.deepEqual(await proof, {
      kind: "error",
      message: "the proof source or its imports changed; check the proof again",
    });
    await shutdown();
  },
);

test("server resolveth a nested project's git-pinned library", async (context) => {
  const root = tempRoot(context, "tung-lsp-library-");
  const repository = path.join(root, "library");
  const project = path.join(root, "project");
  fs.mkdirSync(repository);
  fs.mkdirSync(project);
  fs.writeFileSync(
    path.join(repository, "value.tung"),
    "show let value:ℤ ^ +42",
  );
  const git = (...args: string[]) =>
    childProcess.execFileSync("git", args, { encoding: "utf8" }).trim();
  git("init", "--quiet", repository);
  git("-C", repository, "config", "user.name", "Tung Test");
  git("-C", repository, "config", "user.email", "tung-test@example.invalid");
  git("-C", repository, "add", ".");
  git(
    "-C",
    repository,
    "-c",
    "commit.gpgsign=false",
    "commit",
    "--quiet",
    "-m",
    "library",
  );
  const commit = git("-C", repository, "rev-parse", "HEAD");
  fs.writeFileSync(
    path.join(project, "tung.yaml"),
    `dependencies:\n  sample:\n    repo: ../library\n    hash: "${commit}"\n`,
  );
  const mainPath = path.join(project, "main.tung");
  const source = "bring value.tung let answer:ℤ ^ value";
  fs.writeFileSync(mainPath, source);
  const uri = pathToFileURL(mainPath).href;
  const { connection, request, shutdown } = await startServer(context, root);
  const diagnostics = nextDiagnostics(connection, uri);
  connection.sendNotification("textDocument/didOpen", {
    textDocument: { uri, languageId: "tung", version: 1, text: source },
  });
  assert.deepEqual((await diagnostics).diagnostics, []);
  assert.equal(await request("tung/libraryPath"), "");
  const definition = await request("textDocument/definition", {
    textDocument: { uri },
    position: positionOf(source, "value", 1),
  });
  assert.equal(
    definition.uri,
    pathToFileURL(
      fs.realpathSync(
        path.join(
          project,
          ".tung",
          "libraries",
          "sample",
          commit,
          "value.tung",
        ),
      ),
    ).href,
  );
  await shutdown();
});
type DiagnosticWaiter = (params: PublishDiagnosticsParams) => void;
const diagnosticWaiters = new WeakMap<
  MessageConnection,
  Set<DiagnosticWaiter>
>();
const nextDiagnostics = (
  connection: MessageConnection,
  uri: string,
  accept: (params: PublishDiagnosticsParams) => boolean = () => true,
  // unused things come as hints, which tests of problems leave out.
  hints = false,
) => {
  let waiters = diagnosticWaiters.get(connection);
  if (!waiters) {
    const added = new Set<DiagnosticWaiter>();
    diagnosticWaiters.set(connection, added);
    connection.onNotification(
      "textDocument/publishDiagnostics",
      (params: PublishDiagnosticsParams) => {
        for (const receive of added) receive(params);
      },
    );
    waiters = added;
  }
  const present = waiters;
  return new Promise<PublishDiagnosticsParams>((resolve, reject) => {
    const timeout = setTimeout(() => {
      present.delete(receive);
      reject(new Error(`timed out waiting for diagnostics for ${uri}`));
    }, 30000);
    const receive = (published: PublishDiagnosticsParams) => {
      const params = {
        ...published,
        diagnostics: published.diagnostics.filter(
          ({ severity }) => hints || severity !== 4,
        ),
      };
      if (params.uri !== uri || !accept(params)) return;
      clearTimeout(timeout);
      present.delete(receive);
      resolve(params);
    };
    present.add(receive);
  });
};
const requestQueue = (connection: MessageConnection, method: string) => {
  const queued: true[] = [];
  const waiting: (() => void)[] = [];
  connection.onRequest(method, () => {
    const resolve = waiting.shift();
    if (resolve) resolve();
    else queued.push(true);
    return null;
  });
  return {
    next() {
      if (queued.length) {
        queued.shift();
        return Promise.resolve();
      }
      return new Promise<void>((resolve, reject) => {
        const timeout = setTimeout(
          () => reject(new Error(`timed out waiting for ${method}`)),
          30000,
        );
        waiting.push(() => {
          clearTimeout(timeout);
          resolve();
        });
      });
    },
  };
};
// the server publisheth plain messages.
const messageText = ({ message }: Diagnostic) =>
  typeof message === "string" ? message : message.value;
const positionOf = (text: string, needle: string, occurrence = 0) => {
  let offset = -1;
  for (let found = 0; found <= occurrence; found += 1) {
    offset = text.indexOf(needle, offset + 1);
  }
  assert(offset >= 0, needle);
  const before = text.slice(0, offset).split("\n");
  return { line: before.length - 1, character: before.at(-1)?.length ?? 0 };
};
const decodedSemanticTokens = (data: number[], tokenTypes: string[]) => {
  const result = new Map<string, string>();
  let line = 0;
  let character = 0;
  for (let index = 0; index < data.length; index += 5) {
    line += data[index];
    character =
      data[index] === 0 ? character + data[index + 1] : data[index + 1];
    result.set(`${line}:${character}`, tokenTypes[data[index + 3]]);
  }
  return result;
};
const positionKey = ({ line, character }: Position) => {
  return `${line}:${character}`;
};
