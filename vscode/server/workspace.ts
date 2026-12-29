// workspace-wide index over document models. models take their syntax, and
// navigation its names, from the compiler: `ready` fetcheth what is missing
// before a request, and text and file changes invalidate models and caches.
// a written name resolveth as checking resolved it, else to a local binder
// in scope, else through the module's visible names; nothing is guessed.
//
// `WorkspaceIndex` owneth one pending or resolved syntax request per
// document text and version, shared by navigation, checks, and
// highlighting; edits cancel it, obsolete replies cannot refill the cache,
// and every request awaiteth the syntax it needeth. a name resolveth to a
// document's `Definition` or to a `PrimitiveDefinition`, which hath no
// declaration, file, or range, so a feature that needeth a declaration
// narroweth first. a pattern binder that nameth a visible constructor is
// that constructor, and a field `type.field` is the named slot of its type's
// constructor. navigation fetcheth names for open documents, and references
// and rename for every document. a bring path's module is the file its
// document's names report, matched to a document by real path; the editor
// resolveth no bring itself. an edit forgetteth the names of documents that
// reached the edited file, and a created or deleted file forgetteth all.
import * as childProcess from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import type { Location, Position, Range } from "vscode-languageserver/node";
import {
  analyzeDocument,
  findDefinition,
  nameRange,
  roleLabel,
  smallestRegion,
  tokenAtPosition,
  type Definition,
  type DocumentModel,
} from "./analysis.ts";
import {
  emptyNames,
  emptySyntax,
  toFilePath,
  type SourceNames,
  type SourceSyntax,
} from "./checker.ts";
import { languageNames, type SourceToken } from "./syntax.ts";
// a primitive type or operation, which no document declareth.
type PrimitiveDefinition = {
  primitive: true;
  name: string;
  bareName: string;
  role: "type" | "function";
  detail: string;
  uri?: undefined;
  token?: undefined;
  documentation?: string;
};
// what a written name refereth to.
type Referent = Definition | PrimitiveDefinition;
// a name as a completion would write it, and what it refereth to.
type Completion = { label: string; definition: Referent };
type Pending<Result> = { result: Promise<Result>; cancel(): void };
type DocumentSnapshot = {
  text: string;
  version: number;
  request?: Pending<SourceSyntax | undefined>;
  syntax?: SourceSyntax;
  namesRequest?: Pending<SourceNames | undefined>;
  names?: SourceNames;
  model?: DocumentModel;
};
type SyntaxSource = {
  highlight(source: string, version: number): Pending<SourceSyntax | undefined>;
  names?(
    document: { uri: string; text: string },
    texts: [string, string][],
    version: number,
  ): Pending<SourceNames | undefined>;
};
type DocumentLike = { uri: string; version?: number; getText(): string };
type DocumentStore = {
  get(uri: string): DocumentLike | undefined;
  all(): DocumentLike[];
};
const skippedDirectories = new Set([
  ".git",
  ".tung",
  "dist-newstyle",
  "node_modules",
]);
class WorkspaceIndex {
  roots: string[] = [];
  libraryRoots: string[] = [];
  // navigation and colouring share one versioned compiler snapshot per uri.
  cache = new Map<string, DocumentSnapshot>();
  fileUris: string[] = [];
  filesDirty = true;
  modelsCache: DocumentModel[] | undefined = undefined;
  // each known file's real path, as the compiler nameth it, to its uri.
  realUris: Map<string, string> | undefined = undefined;
  constructor(
    public documents: DocumentStore,
    public compiler?: SyntaxSource,
  ) {}
  configure(roots: string[], libraryRoots: string[] = []) {
    this.roots = [
      ...new Set(roots.filter(Boolean).map((root) => path.resolve(root))),
    ];
    this.libraryRoots = [
      ...new Set(
        libraryRoots.filter(Boolean).map((root) => path.resolve(root)),
      ),
    ];
    this.invalidateFiles();
  }
  // a changed document maketh stale the names of every document that
  // bringeth it.
  invalidate(uri: string) {
    this.snapshot(uri, this.documents.get(uri)?.getText());
    const file = realPath(toFilePath(uri));
    for (const entry of this.cache.values()) {
      if (file && Object.values(entry.names?.files ?? {}).includes(file))
        forgetNames(entry);
    }
    this.invalidateDerived();
  }
  // a file appearing or vanishing may change where any bring resolveth.
  invalidateFiles() {
    this.filesDirty = true;
    this.realUris = undefined;
    for (const entry of this.cache.values()) forgetNames(entry);
    this.invalidateDerived();
  }
  invalidateDerived() {
    this.modelsCache = undefined;
  }
  async syntax(
    uri: string,
    text: string | undefined,
    version = this.versionOf(uri),
  ): Promise<SourceSyntax> {
    const entry = this.snapshot(uri, text, version);
    if (!this.compiler || !entry) return emptySyntax;
    entry.request ||= this.compiler.highlight(entry.text, entry.version);
    if (entry.syntax) return entry.syntax;
    const syntax = await entry.request.result;
    if (this.cache.get(uri) !== entry) return emptySyntax;
    if (!entry.syntax) {
      entry.syntax = syntax || emptySyntax;
      entry.model = undefined;
      this.invalidateDerived();
    }
    return entry.syntax;
  }
  // the compiler resolveth the document's brings, reading open documents'
  // unsaved texts.
  async names(uri: string): Promise<SourceNames> {
    const model = this.model(uri);
    const entry = this.cache.get(uri);
    if (!this.compiler?.names || !model || !entry) return emptyNames;
    entry.namesRequest ||= this.compiler.names(
      model,
      this.openTexts(),
      entry.version,
    );
    if (entry.names) return entry.names;
    const names = await entry.namesRequest.result;
    if (this.cache.get(uri) !== entry) return emptyNames;
    entry.names ||= names || emptyNames;
    return entry.names;
  }
  namesOf(uri: string) {
    return this.cache.get(uri)?.names ?? emptyNames;
  }
  // the unsaved text of each open file document, by path.
  openTexts(): [string, string][] {
    return this.documents.all().flatMap((document) => {
      const file = toFilePath(document.uri);
      return file ? [[file, document.getText()] as [string, string]] : [];
    });
  }
  // the texts of every module a document reacheth, as its names resolved
  // them; a change to one supersedeth a result that read it.
  reachedTexts(uri: string): [string, string | undefined][] {
    return Object.entries(this.namesOf(uri).files).map(([importPath, file]) => [
      importPath,
      this.textOf(this.fileUri(file)),
    ]);
  }
  // a file the compiler named, as the uri the workspace knoweth it by.
  fileUri(file: string) {
    if (!this.realUris) {
      this.realUris = new Map();
      for (const uri of this.knownUris()) {
        const real = realPath(toFilePath(uri));
        if (real) this.realUris.set(real, uri);
      }
    }
    return this.realUris.get(file) ?? pathToFileURL(file).href;
  }
  clearSyntax() {
    for (const entry of this.cache.values()) {
      entry.request?.cancel();
      entry.namesRequest?.cancel();
    }
    this.cache.clear();
    this.invalidateDerived();
  }
  versionOf(uri: string) {
    return this.documents.get(uri)?.version || 0;
  }
  snapshot(
    uri: string,
    text: string | undefined,
    version = this.versionOf(uri),
  ) {
    const previous = this.cache.get(uri);
    if (previous?.text === text && previous?.version === version)
      return previous;
    previous?.request?.cancel();
    previous?.namesRequest?.cancel();
    if (text === undefined) {
      this.cache.delete(uri);
      return undefined;
    }
    const entry: DocumentSnapshot = { text, version };
    this.cache.set(uri, entry);
    return entry;
  }
  // syntax for every known document, and names for the open ones, or for
  // every document when a request searcheth them all.
  async ready(everywhere = false) {
    if (!this.compiler) return;
    await Promise.all(
      this.knownUris().map((uri) => this.syntax(uri, this.textOf(uri))),
    );
    const uris = everywhere
      ? this.knownUris()
      : this.documents.all().map(({ uri }) => uri);
    await Promise.all(uris.map((uri) => this.names(uri)));
  }
  knownUris() {
    const uris = new Set(this.workspaceFileUris());
    for (const document of this.documents.all()) uris.add(document.uri);
    return [...uris];
  }
  textOf(uri: string) {
    const open = this.documents.get(uri);
    if (open) return open.getText();
    const file = toFilePath(uri);
    if (!file || !fs.existsSync(file)) return undefined;
    return fs.readFileSync(file, "utf8");
  }
  model(uri: string) {
    const text = this.textOf(uri);
    return text === undefined ? undefined : this.modelForText(uri, text);
  }
  modelForText(uri: string, text: string): DocumentModel {
    const entry = this.snapshot(uri, text)!;
    if (entry.model) return entry.model;
    entry.model = analyzeDocument(text, uri, entry.syntax);
    this.invalidateDerived();
    return entry.model;
  }
  models() {
    this.modelsCache ||= this.knownUris().flatMap(
      (uri) => this.model(uri) ?? [],
    );
    return this.modelsCache;
  }
  workspaceFileUris() {
    if (!this.filesDirty) return this.fileUris;
    const roots = new Set([...this.roots, ...this.libraryRoots]);
    const files: string[] = [];
    for (const root of roots) collectFiles(root, files);
    this.fileUris = [...new Set(files.map((file) => pathToFileURL(file).href))];
    this.filesDirty = false;
    return this.fileUris;
  }
  // a global as the compiler nameth it: its module is `<root>` for the
  // document itself, `<primitive>`, or a bring path the document reacheth.
  definitionOf(
    model: DocumentModel,
    module: string,
    name: string,
  ): Referent | undefined {
    const bare = name.startsWith("recur ") ? name.slice("recur ".length) : name;
    if (module === "<primitive>") return primitiveNamed(bare);
    const target =
      module === "<root>" ? model : this.importModel(model, module);
    if (!target) return undefined;
    const global = (written: string) =>
      target.definitions.find(
        (definition) => !definition.local && definition.bareName === written,
      );
    // a field `bundle.field` is a member of its bundle; one that holdeth a
    // parent hath no declaration of its own, and resolveth to its bundle.
    const dot = bare.lastIndexOf(".");
    if (dot > 0) {
      const family = global(bare.slice(0, dot));
      const region =
        family && smallestRegion(target.regions, family.token.offset, "bundle");
      return (
        (region &&
          target.definitions.find(
            (definition) =>
              definition.bareName === bare.slice(dot + 1) &&
              region.startOffset <= definition.token.offset &&
              definition.token.offset <= region.endOffset,
          )) ??
        family
      );
    }
    return global(bare);
  }
  resolveAt(
    uri: string,
    position: Position,
  ): { model?: DocumentModel; token?: SourceToken; definition?: Referent } {
    const model = this.model(uri);
    const token = model && tokenAtPosition(model, position);
    if (!model || !token || token.kind !== "name") return { model, token };
    const found = (definition: Referent | undefined) => ({
      model,
      token,
      definition,
    });
    const names = this.namesOf(uri);
    const resolved = names.resolved.find(([start]) => start === token.offset);
    if (resolved)
      return found(this.definitionOf(model, resolved[2], resolved[3]));
    if (model.roles.get(token.index)?.type === "property")
      return found(undefined);
    const visible = names.visible.find(([written]) => written === token.text);
    const local = token.text.includes("~")
      ? undefined
      : findDefinition(model, token, token.offset);
    // a pattern binder that nameth a visible constructor is that constructor,
    // and a requirement input that nameth any visible name is that name.
    if (
      local &&
      !(local.input && visible) &&
      !(local.role === "parameter" && visible?.[3])
    ) {
      return found(local);
    }
    return found(visible && this.definitionOf(model, visible[1], visible[2]));
  }
  // every occurrence that resolveth to the definition, in one document or all.
  references(
    definition: Referent | undefined,
    includeDeclaration = true,
    only?: string,
  ): Location[] {
    if (!definition) return [];
    const key = definitionKey(definition);
    const locations: Location[] = [];
    for (const model of this.models()) {
      if (only && model.uri !== only) continue;
      for (const token of model.occurrences) {
        const resolved = this.resolveAt(model.uri, {
          line: token.line,
          character: token.char,
        }).definition;
        if (resolved && definitionKey(resolved) === key) {
          locations.push({ uri: model.uri, range: nameRange(token) });
        }
      }
    }
    // a primitive hath no declaration. a declaration's own name resolveth to
    // it too; the caller decideth.
    if (definition.primitive) return locations;
    const declaration: Location = {
      uri: definition.uri,
      range: definition.selectionRange,
    };
    const declared = ({ uri, range }: Location) =>
      uri === declaration.uri && sameRange(range, declaration.range);
    if (!includeDeclaration)
      return locations.filter((location) => !declared(location));
    if (!locations.some(declared)) locations.unshift(declaration);
    return locations;
  }
  implementations(definition: Referent | undefined): Location[] {
    if (!definition || definition.role !== "class") return [];
    return this.models().flatMap((model) =>
      model.instances
        .filter(({ className }) => className === definition.bareName)
        .map(({ uri, range }) => ({ uri, range })),
    );
  }
  // the module a bring path of a document reacheth, as its names resolved it.
  importModel(model: DocumentModel | undefined, importPath: string) {
    const file = model && this.namesOf(model.uri).files[importPath];
    return file ? this.model(this.fileUri(file)) : undefined;
  }
  completions(uri: string, position: Position): Completion[] {
    const model = this.model(uri);
    if (!model) return [];
    const token = tokenAtPosition(model, position);
    const offset = token?.offset ?? model.text.length;
    const local = model.definitions
      .filter(
        ({ scopeStart, scopeEnd }) =>
          scopeStart <= offset && offset <= scopeEnd,
      )
      .map((definition) => ({ label: definition.bareName, definition }));
    const visible = this.namesOf(uri).visible.flatMap(
      ([written, module, name]) => {
        const definition = this.definitionOf(model, module, name);
        return definition ? [{ label: written, definition }] : [];
      },
    );
    return uniqueByKey([...local, ...visible], ({ label }) => label);
  }
  modulePaths(uri: string) {
    const current = toFilePath(uri);
    const result = new Set<string>();
    for (const model of this.models()) {
      const file = toFilePath(model.uri);
      if (!file || file === current) continue;
      const relative = current && path.relative(path.dirname(current), file);
      if (relative) result.add(normalPath(relative));
      for (const root of this.libraryRoots) {
        const relative = path.relative(root, file);
        if (
          relative &&
          !relative.startsWith(".." + path.sep) &&
          relative !== ".." &&
          !path.isAbsolute(relative)
        ) {
          result.add(normalPath(relative));
        }
      }
    }
    return [...result]
      .filter(
        (name) => name && (!name.startsWith("../") || name.endsWith(".tung")),
      )
      .sort();
  }
  primitiveCompletions(): Completion[] {
    return [
      ...languageNames.primitiveTypes,
      ...languageNames.primitiveFunctions,
    ].map((name) => ({
      label: name,
      definition: primitiveNamed(name)!,
    }));
  }
}
const collectFiles = (root: string, result: string[]) => {
  if (!root || !fs.existsSync(root)) return;
  let entries;
  try {
    entries = fs.readdirSync(root, { withFileTypes: true });
  } catch {
    return;
  }
  for (const entry of entries) {
    if (entry.isDirectory() && skippedDirectories.has(entry.name)) continue;
    const file = path.join(root, entry.name);
    if (entry.isDirectory()) collectFiles(file, result);
    if (entry.isFile() && entry.name.endsWith(".tung")) result.push(file);
  }
};
// what the built-in names are, as a hover sheweth it.
const primitiveHelp = new Map([
  [
    "𝕀",
    "the interval from `0` to `1`. it is only the input of a function or a path.",
  ],
  [
    "path",
    "`A path a b`, with `A: [𝕀; *]`, is the type of paths from `a: 0 A` to `b: 1 A`.",
  ],
  [
    "coerce",
    "`A coerce r s a`, with `a: r A`, carrieth `a` along `A` to `s A`.",
  ],
  ["transport", "`A transport a` is `A coerce 0 1 a`."],
  ["effect", "the type of an action the runner performeth."],
  [
    "compose",
    "`{i ^ {j = 0 ^ u, …}} compose r s a` composeth `a` from `r` to `s`, the sides fixing it on their faces.",
  ],
]);
// a name the compiler resolveth to `<primitive>`, if the metadata listeth it.
const primitiveNamed = (name: string): PrimitiveDefinition | undefined => {
  const role = languageNames.primitiveTypes.includes(name)
    ? "type"
    : languageNames.primitiveFunctions.includes(name)
      ? "function"
      : undefined;
  if (!role) return undefined;
  return {
    primitive: true,
    name,
    bareName: name,
    role,
    detail: `built-in ${roleLabel(role)} ${name}`,
    documentation: primitiveHelp.get(name),
  };
};
const definitionKey = (definition: Referent) =>
  definition.primitive ? `<primitive>:${definition.bareName}` : definition.id;
const uniqueByKey = <Item>(
  items: Item[],
  keyOf: (item: Item) => unknown = (item) => item,
) => {
  const seen = new Set();
  return items.filter((item) => {
    const key = keyOf(item);
    if (seen.has(key)) return false;
    seen.add(key);
    return true;
  });
};
const sameRange = (left: Range, right: Range) => {
  return (
    left.start.line === right.start.line &&
    left.start.character === right.start.character &&
    left.end.line === right.end.line &&
    left.end.character === right.end.character
  );
};
const normalPath = (file: string) =>
  path.normalize(file).split(path.sep).join("/");
const forgetNames = (entry: DocumentSnapshot) => {
  entry.namesRequest?.cancel();
  entry.namesRequest = undefined;
  entry.names = undefined;
};
const realPath = (file: string | undefined) => {
  try {
    return file ? fs.realpathSync(file) : undefined;
  } catch {
    return undefined;
  }
};
const resolveLibraryPaths = (
  declared: string[],
  configured: unknown,
  inherited: string | undefined,
): string[] => {
  const settings = Array.isArray(configured)
    ? configured.filter(
        (entry): entry is string => typeof entry === "string" && Boolean(entry),
      )
    : [];
  const environment = inherited?.split(path.delimiter).filter(Boolean) || [];
  return [
    ...new Set(
      [...declared, ...settings, ...environment].map((root) =>
        path.resolve(root),
      ),
    ),
  ];
};
const readDeclaredLibraryPaths = (
  executable: string | undefined,
  projects: string[],
): string[] => {
  if (!executable) return [];
  const roots: string[] = [];
  for (const project of projects) {
    try {
      const output = childProcess.execFileSync(
        executable,
        ["--library-paths", project],
        { encoding: "utf8", timeout: 60_000 },
      );
      roots.push(...output.split(/\r?\n/u).filter(Boolean));
    } catch (error) {
      const output =
        error && typeof error === "object" && "stdout" in error
          ? String(error.stdout).trim()
          : "";
      throw new Error(
        `cannot resolve libraries for ${project}: ${output || String(error)}`,
      );
    }
  }
  return roots;
};
export {
  readDeclaredLibraryPaths,
  resolveLibraryPaths,
  toFilePath,
  uniqueByKey,
  WorkspaceIndex,
};
export type { Completion, PrimitiveDefinition, Referent };
