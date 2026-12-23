# Makefile for Danger
#
# Quick start:
#   make           # check prerequisites, build danger + mir-llvm, ensure Rattle toolchain
#   make install   # install the `danger` binary into $(BINDIR) (default: ~/.local/bin)
#   make test      # run the workspace test suite
#   make help      # list all targets

.DEFAULT_GOAL := all

PREFIX ?= $(HOME)/.local
BINDIR ?= $(PREFIX)/bin
DANGER_BIN := target/release/danger
MIR_LLVM_BIN := rattle/rattle/tools/mir-llvm/target/release/mir-llvm
ANTT_BIN := rattle/antt/target/release/antt

UNAME_S := $(shell uname -s)
UNAME_M := $(shell uname -m)
HAS_BREW := $(shell command -v brew 2>/dev/null)
HAS_CARGO := $(shell command -v cargo 2>/dev/null)
HAS_RUSTC := $(shell command -v rustc 2>/dev/null)
HAS_CLANG := $(shell command -v clang 2>/dev/null)
HAS_Z3 := $(shell command -v z3 2>/dev/null)

.PHONY: all help check-deps build build-full antt toolchain install uninstall test test-all demo doctor clean

all: check-deps build toolchain
	@printf "\n"
	@printf "Danger build complete.\n"
	@printf "  danger:   %s\n" "$(CURDIR)/$(DANGER_BIN)"
	@if [ -x "$(MIR_LLVM_BIN)" ]; then \
		printf "  mir-llvm: %s\n" "$(CURDIR)/$(MIR_LLVM_BIN)"; \
	fi
	@if [ -x "$(ANTT_BIN)" ]; then \
		printf "  antt:     %s\n" "$(CURDIR)/$(ANTT_BIN)"; \
	fi
	@printf "\nNext steps:\n"
	@printf "  make install   # install danger to %s/danger\n" "$(BINDIR)"
	@printf "  make demo      # run the self-contained lost-update demo\n"
	@printf "  make doctor    # inspect your toolchain and PATH\n"
	@if [ ! -x "$(ANTT_BIN)" ]; then \
		printf "  make antt      # optional: build the AnTT proof checker\n"; \
	fi
	@if [ -n "$(HAS_BREW)" ]; then \
		printf "\nTip: Homebrew is available. For prebuilt releases instead of building from source:\n"; \
		printf "  brew tap jackdanger/tap && brew install danger\n"; \
	fi

help:
	@printf "Danger Makefile targets:\n"
	@printf "  make              Check deps, build danger + mir-llvm, and install Rattle toolchain if missing\n"
	@printf "  make build        Build danger CLI and mir-llvm backend (release)\n"
	@printf "  make build-full   Build danger CLI, mir-llvm, and AnTT proof checker (release)\n"
	@printf "  make antt         Build only the AnTT proof checker (release)\n"
	@printf "  make toolchain    Download/install the prebuilt Rattle + LLVM toolchain if missing\n"
	@printf "  make install      Install danger to $(BINDIR) (override with PREFIX=... or BINDIR=...)\n"
	@printf "  make uninstall    Remove $(BINDIR)/danger\n"
	@printf "  make test         Run cargo test for danger and danger-rt\n"
	@printf "  make test-all     Run tests for danger, mir-llvm, and AnTT (if present)\n"
	@printf "  make demo         Run the built danger demo\n"
	@printf "  make doctor       Run danger doctor\n"
	@printf "  make clean        Remove Cargo build artifacts\n"

check-deps:
	@missing=0; \
	if [ -z "$(HAS_CARGO)" ] || [ -z "$(HAS_RUSTC)" ]; then \
		printf "error: cargo/rustc not found on PATH.\n" >&2; \
		if [ -n "$(HAS_BREW)" ]; then \
			printf "  Install via rustup (recommended): curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh\n" >&2; \
			printf "  Or via Homebrew:                  brew install rustup && rustup-init -y\n" >&2; \
		else \
			printf "  Install stable Rust: curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh\n" >&2; \
		fi; \
		missing=1; \
	fi; \
	if [ "$(UNAME_S)" = "Darwin" ] && [ -z "$(HAS_CLANG)" ]; then \
		printf "warning: clang not found. Install Apple Command Line Tools:\n" >&2; \
		printf "  xcode-select --install\n" >&2; \
	fi; \
	if [ -z "$(HAS_Z3)" ]; then \
		if [ -n "$(HAS_BREW)" ]; then \
			printf "note: optional z3 SMT solver not found (brew install z3)\n"; \
		elif [ "$(UNAME_S)" = "Linux" ]; then \
			printf "note: optional z3 SMT solver not found (apt install z3 / dnf install z3)\n"; \
		fi; \
	fi; \
	if [ "$$missing" -ne 0 ]; then exit 1; fi
	@if [ -n "$(HAS_BREW)" ]; then \
		printf "info: Homebrew detected (%s). Tip: prebuilt releases are on \`brew install jackdanger/tap/danger\`.\n" "$(HAS_BREW)"; \
	fi

build: check-deps
	@scripts/build-toolchain.sh

build-full: check-deps
	@scripts/build-toolchain.sh --with-antt

antt: check-deps
	@if [ -f rattle/antt/Cargo.toml ]; then \
		printf "Building AnTT proof checker (release)...\n"; \
		cargo build --release --manifest-path rattle/antt/Cargo.toml --package antt; \
	else \
		printf "rattle/antt/Cargo.toml not found; skipping.\n"; \
	fi

toolchain: build
	@if ./$(DANGER_BIN) toolchain path >/dev/null 2>&1; then \
		printf "info: Rattle/LLVM toolchain already installed at %s\n" "$$(./$(DANGER_BIN) toolchain path)"; \
	else \
		printf "Attempting to install prebuilt Rattle + LLVM toolchain...\n"; \
		if ./$(DANGER_BIN) toolchain install; then \
			printf "info: Rattle + LLVM toolchain installed.\n"; \
		else \
			printf "warning: could not auto-install prebuilt Rattle + LLVM toolchain (offline or unsupported platform).\n" >&2; \
			printf "  The danger CLI and local model checker are still ready to use.\n" >&2; \
			printf "  Retry later with: %s toolchain install\n" "$(CURDIR)/$(DANGER_BIN)" >&2; \
			if [ "$(UNAME_S)" = "Darwin" ] && [ -n "$(HAS_BREW)" ]; then \
				printf "  Tip: \`brew install llvm\` provides clang/lld if building LLVM targets locally.\n" >&2; \
			fi; \
		fi; \
	fi

install: build
	@mkdir -p "$(BINDIR)"
	@cp "$(DANGER_BIN)" "$(BINDIR)/danger.tmp"
	@chmod 755 "$(BINDIR)/danger.tmp"
	@mv -f "$(BINDIR)/danger.tmp" "$(BINDIR)/danger"
	@printf "Installed danger to %s/danger\n" "$(BINDIR)"
	@case ":$$PATH:" in \
		*":$(BINDIR):"*) ;; \
		*) \
			printf "\nwarning: %s is not on your PATH.\n" "$(BINDIR)" >&2; \
			printf "  Add it to your shell profile: export PATH=\"%s:\$$PATH\"\n" "$(BINDIR)" >&2 ;; \
	esac
	@active="$$(command -v danger 2>/dev/null || true)"; \
	if [ -n "$$active" ] && [ "$$active" != "$(BINDIR)/danger" ]; then \
		printf "\nwarning: %s currently shadows %s/danger on your PATH.\n" "$$active" "$(BINDIR)" >&2; \
	fi
	@if [ -n "$(HAS_BREW)" ]; then \
		brew_prefix="$$(brew --prefix 2>/dev/null || true)"; \
		if [ -n "$$brew_prefix" ] && [ -e "$$brew_prefix/bin/danger" ] && [ "$$brew_prefix/bin/danger" != "$(BINDIR)/danger" ]; then \
			printf "\nnote: Homebrew also has danger installed at %s/bin/danger.\n" "$$brew_prefix"; \
			printf "  Run \`brew uninstall danger\` to use only the source build, or \`rm %s/danger\` to use Homebrew.\n" "$(BINDIR)"; \
		else \
			printf "\nTip: To stay on Homebrew releases instead of source builds, run:\n"; \
			printf "  brew tap jackdanger/tap && brew install danger\n"; \
		fi; \
	fi
	@printf "\nVerify with:\n"
	@printf "  danger --version\n"
	@printf "  danger demo\n"
	@printf "  danger doctor\n"

uninstall:
	@if [ -e "$(BINDIR)/danger" ] || [ -L "$(BINDIR)/danger" ]; then \
		rm -f "$(BINDIR)/danger"; \
		printf "Removed %s/danger\n" "$(BINDIR)"; \
	else \
		printf "Nothing to remove at %s/danger\n" "$(BINDIR)"; \
	fi

test: check-deps
	@cargo test --manifest-path Cargo.toml

test-all: check-deps
	@scripts/build-toolchain.sh --test
	@if [ -f rattle/antt/Cargo.toml ]; then \
		cargo test --manifest-path rattle/antt/Cargo.toml; \
	fi

demo: build
	@./$(DANGER_BIN) demo

doctor: build
	@./$(DANGER_BIN) doctor

clean:
	@cargo clean --manifest-path Cargo.toml
	@printf "Cleaned root workspace target/. To also clean sub-workspaces:\n"
	@printf "  cargo clean --manifest-path rattle/rattle/tools/mir-llvm/Cargo.toml\n"
	@printf "  cargo clean --manifest-path rattle/antt/Cargo.toml\n"
