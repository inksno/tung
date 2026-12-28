-- | public source services, diagnostics, the editor session, and library api.
-- internal modules remain hidden by the cabal package.
module Tung
  ( Token (..),
    SourceSpan (..),
    SourceFailure (..),
    Piece (..),
    PieceKind (..),
    Placement (..),
    lexPieces,
    renderPiece,
    outlineSource,
    outlineLevels,
    outlineCore,
    outlineNormal,
    outlineReplay,
    tokenSpan,
    Tree (..),
    Leaf (..),
    NodeKind (..),
    sourceTree,
    treeText,
    treeSpan,
    Diagnostic (..),
    DiagnosticKind (..),
    HostBinding (..),
    HostSignature (..),
    HostType (..),
    ModuleId (..),
    SymbolId (..),
    modelSymbol,
    Project (..),
    formatSource,
    SourceSyntax (..),
    DeclarationSummary (..),
    ImportSummary (..),
    sourceSyntaxSummary,
    lexTokens,
    keywordNames,
    languageMetadata,
    renderFileDiagnostic,
    failureDiagnostic,
    goalMessage,
    goalDiagnostics,
    proofReport,
    resolveLibraryRoots,
    findManifest,
    proofAxiomPolicy,
    axiomPolicy,
    cacheDirectory,
    readLibraryImportFiles,
    readLibraryImports,
    loadProjectFile,
    loadProjectSource,
    loadEditorProject,
    hostBindings,
    editorSession,
  )
where

import Data.List (intercalate)
import Tung.Concrete (Leaf (..), NodeKind (..), Tree (..), treeSpan, treeText)
import Tung.Core.Outline (outlineCore, outlineLevels, outlineNormal, outlineReplay)
import Tung.Diagnostic
import Tung.Editor (editorSession)
import Tung.Format (formatSource)
import Tung.Highlight (DeclarationSummary (..), ImportSummary (..), SourceSyntax (..), sourceSyntaxSummary)
import Tung.Identity
import Tung.Library (axiomPolicy, cacheDirectory, findManifest, proofAxiomPolicy, readLibraryImportFiles, readLibraryImports, resolveLibraryRoots)
import Tung.Primitive
import Tung.Project
import Tung.Source.Outline (outlineSource)
import Tung.Source.Parse (sourceTree)
import Tung.Token (Piece (..), PieceKind (..), Placement (..), SourceFailure (..), SourceSpan (..), Token (..), keywordNames, lexPieces, lexTokens, renderPiece, specialNameChars, tokenSpan)

-- compiler-owned language metadata consumed by editor and documentation tools.
languageMetadata :: String
languageMetadata =
  "{\"keywords\":["
    ++ intercalate "," (map json keywordNames)
    ++ "],\"primitiveTypes\":["
    ++ intercalate "," (map json builtInTypeNames)
    ++ "],\"primitiveFunctions\":["
    ++ intercalate "," (map json builtInFunctionNames)
    ++ "],\"specialNameChars\":"
    ++ json specialNameChars
    ++ "}\n"
  where
    json value = "\"" ++ concatMap (\c -> if c `elem` "\"\\" then ['\\', c] else [c]) value ++ "\""
