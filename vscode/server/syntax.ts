// tokens and bracket structure over the compiler's concrete syntax. the
// compiler lexeth and parseth; this module only placeth its tokens by line.
import generatedLanguageNames from "../generated/language-names.json";
import type { SourceSyntax } from "./checker.ts";

const closeForOpen = new Map([
  ["(", ")"],
  ["[", "]"],
  ["<{", "}"],
  [">{", "}"],
  ["{", "}"],
]);
const closingDelimiters = new Set(closeForOpen.values());

// UTF-16 offset to zero-based line and character, advancing monotonically when
// queried in order.
const linePositions = (text: string) => {
  const starts = [0];
  for (const newline of text.matchAll(/\r\n|\r|\n/g)) {
    starts.push(newline.index + newline[0].length);
  }
  let line = 0;
  return (offset: number) => {
    while (line > 0 && starts[line] > offset) line -= 1;
    while (line + 1 < starts.length && starts[line + 1] <= offset) line += 1;
    return { line, char: offset - starts[line] };
  };
};

// the compiler's UTF-16 token spans, with lsp line and character positions.
const sourceTokens = (text: string, syntax: SourceSyntax) => {
  const at = linePositions(text);
  return syntax.tokens.map(([offset, endOffset, kind], index) => {
    const start = at(offset);
    const end = at(endOffset);
    return {
      index,
      kind,
      text: text.slice(offset, endOffset),
      offset,
      line: start.line,
      char: start.char,
      endOffset,
      endLine: end.line,
      endChar: end.char,
    };
  });
};
type SourceToken = ReturnType<typeof sourceTokens>[number];

// one scan findeth depths and matching delimiters; an unmatched close
// neither pairth nor goeth below depth zero.
type TokenStructure = {
  depths: number[];
  forward: Map<number, number>;
  backward: Map<number, number>;
};
const structureCache = new WeakMap<SourceToken[], TokenStructure>();
const tokenStructure = (tokens: SourceToken[]): TokenStructure => {
  const cached = structureCache.get(tokens);
  if (cached) return cached;
  const depths: number[] = [];
  const forward = new Map<number, number>();
  const backward = new Map<number, number>();
  const stack: number[] = [];
  let depth = 0;
  for (const token of tokens) {
    depths.push(depth);
    if (closeForOpen.has(token.text)) {
      depth += 1;
      stack.push(token.index);
    } else if (closingDelimiters.has(token.text)) {
      depth = Math.max(0, depth - 1);
      const open = stack.at(-1);
      if (
        open !== undefined &&
        closeForOpen.get(tokens[open].text) === token.text
      ) {
        stack.pop();
        forward.set(open, token.index);
        backward.set(token.index, open);
      }
    }
  }
  const structure = { depths, forward, backward };
  structureCache.set(tokens, structure);
  return structure;
};
const tokenDepths = (tokens: SourceToken[]) => tokenStructure(tokens).depths;
const bracketPairs = (tokens: SourceToken[]) => tokenStructure(tokens).forward;
const findMatching = (tokens: SourceToken[], openIndex: number) =>
  tokenStructure(tokens).forward.get(openIndex) ?? -1;
const findOpening = (tokens: SourceToken[], closeIndex: number) =>
  tokenStructure(tokens).backward.get(closeIndex) ?? -1;

const lastQualifiedSegment = (name: string) => {
  const separator = name.lastIndexOf("~");
  return separator > 0 && separator + 1 < name.length
    ? name.slice(separator + 1)
    : name;
};

const languageNames = generatedLanguageNames;

export {
  bracketPairs,
  findMatching,
  findOpening,
  languageNames,
  lastQualifiedSegment,
  linePositions,
  sourceTokens,
  tokenDepths,
};
export type { SourceToken };
