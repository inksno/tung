.DEFAULT_GOAL := all
.NOTPARALLEL:

ROOT := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
TONGUE_DIR ?= $(ROOT)/tongue
PREFIX ?= $(HOME)/.local
BIN_DIR ?= $(PREFIX)/bin
NPM_STAMP := $(ROOT)/node_modules/.tung-workspace-stamp

CABAL ?= cabal
NODE ?= node
NPM ?= npm
RUBY ?= ruby
CODE ?= code
BENCH_RUNS ?= 3
BENCH_SIZE ?= 1000
# the built compiler's path, looked up by the shell when a recipe runneth.
TUNG = "$$(cd "$(TONGUE_DIR)" && $(CABAL) list-bin exe:tung)"
# windows runneth only a file named with its executable suffix.
EXE := $(if $(filter Windows_NT,$(OS)),.exe,)

.PHONY: all setup build test check benchmark install \
	compiler-build compiler-test compiler-install runner-check prose-test byspel-test self-test tidy-check \
	editor-deps editor-build editor-test language-metadata extension-package extension-install formula-check version-check

all: build

setup: test install
	@printf 'ready: tung runner and vscode extension\n'

build: compiler-build editor-build

test: prose-test version-check formula-check compiler-test byspel-test self-test editor-test

check: test tidy-check
	@printf 'checking whitespace in the working tree\n'
	@git -C "$(ROOT)" diff --check

# tracked haskell must already satisfy ormolu, and tracked tung must already
# be in canonical form; neither check changeth a file.
tidy-check: compiler-build
	@printf 'checking haskell formatting and tung tidying\n'
	@cd "$(ROOT)" && git ls-files -z '*.hs' | \
		xargs -0 sh -c 'for file; do [ ! -f "$$file" ] || printf "%s\0" "$$file"; done' sh | \
		xargs -0 ormolu --mode check
	@cd "$(ROOT)" && tung=$(TUNG) && status=0 && \
		for file in $$(git ls-files '*.tung'); do \
			[ -f "$$file" ] || continue; \
			"$$tung" --tidy-stdin < "$$file" | cmp -s - "$$file" || { printf 'not canonical: %s\n' "$$file"; status=1; }; \
		done; exit $$status

benchmark: compiler-build
	@printf 'benchmarking tung compiler and evaluator\n'
	@cd "$(TONGUE_DIR)" && $(CABAL) bench tung-benchmark --benchmark-options="--runs $(BENCH_RUNS) --size $(BENCH_SIZE)"

install: compiler-install extension-install

compiler-build:
	@printf 'building tung compiler\n'
	@cd "$(TONGUE_DIR)" && $(CABAL) build exe:tung

compiler-test:
	@printf 'testing tung compiler\n'
	@cd "$(TONGUE_DIR)" && $(CABAL) test all

prose-test:
	@printf 'checking repository prose\n'
	@$(NODE) --test tool/prose.test.mjs

version-check:
	@printf 'checking that every file nameth one version\n'
	@$(NODE) --test tool/version.test.mjs

byspel-test: compiler-build
	@printf 'checking and running byspels\n'
	@TUNG_EXECUTABLE=$(TUNG) $(NODE) --test tool/byspel.test.mjs

# each tung port of a compiler stage against the stage's haskell oracle.
self-test: compiler-build
	@printf 'checking the tung ports against the compiler\n'
	@TUNG_EXECUTABLE=$(TUNG) $(NODE) --test tool/self.test.mjs

$(NPM_STAMP): package.json package-lock.json vscode/package.json
	@$(NPM) ci
	@touch "$@"

editor-deps: $(NPM_STAMP)

language-metadata: compiler-build editor-deps
	@TUNG_EXECUTABLE=$(TUNG) $(NPM) run update:metadata --workspace=tung-vscode

editor-build: language-metadata
	@$(NPM) run build --workspace=tung-vscode

editor-test: compiler-build editor-deps
	@TUNG_EXECUTABLE=$(TUNG) $(NPM) run test --workspace=tung-vscode

formula-check:
	@$(RUBY) -c Formula/tung.rb

extension-package: language-metadata
	@$(NPM) run package --workspace=tung-vscode

extension-install: extension-package
	@$(CODE) --install-extension "$(ROOT)/vscode/dist/tung-vscode.vsix" --force

compiler-install: compiler-build
	@printf 'installing tung runner at %s\n' "$(BIN_DIR)/tung$(EXE)"
	@mkdir -p "$(BIN_DIR)"
	@install -m 755 $(TUNG) "$(BIN_DIR)/tung$(EXE)"
	@$(MAKE) --no-print-directory runner-check

runner-check:
	@printf 'checking installed tung runner\n'
	@printf '%s\n' 'let identity: [@A: *; value: A; A] ^ value' | (cd "$${TMPDIR:-/tmp}" && "$(BIN_DIR)/tung$(EXE)" --check-stdin) | grep -qx 'type ok'
	@printf '%s\n' ' let value ^ 1 ' | (cd "$${TMPDIR:-/tmp}" && "$(BIN_DIR)/tung$(EXE)" --tidy-stdin) | grep -qx 'let value ^ 1'
	@if ! printf '%s' ":$$PATH:" | grep -Fq ':$(BIN_DIR):'; then \
		printf 'add %s to path to run: tung filename.tung\n' "$(BIN_DIR)"; \
	fi
