# Contributing to Danger

Everything you need to hack on Danger lives in this single repository — no submodules or separate fork checkouts required.

## Repository layout

| Path | What it is |
|---|---|
| `crates/dangerc/` | The `danger` CLI, Cargo integration, proc-macro expander, and `.dg` frontend |
| `crates/danger-rt/` | Local model-checking runtime for standalone `.dg` models |
| `rattle/` | Danger's fork of [`anthropics/rattle`](https://github.com/anthropics/rattle) (Apache 2.0; see [`rattle/NOTICE`](rattle/NOTICE) and [`rattle/CHANGES.md`](rattle/CHANGES.md)) |
| `rattle/rattle/` | Rattle compiler, MIR explorer, standard library, and `tools/mir-llvm` |
| `rattle/antt/` | AnTT dependent type theory proof checker (Rust workspace) |
| `rattle/x86-model/` | Formal x86-64 processor and Linux process model |
| `examples/` | Concurrency models (`.dg`) and mixed Rust+Danger Cargo examples with `expect` verdicts |
| `proofs/` | Formal AnTT proofs for Danger's reduction and semantics claims |
| `docs/` | Architecture, CLI, backend, and language guides |

## Quick start (CLI & local checker)

You only need [stable Rust](https://rustup.rs) and a native linker. Root `Cargo.toml` excludes `rattle/`, so building and testing the CLI is fast:

```sh
cargo test
./danger demo
./danger check examples/peterson.dg
```

## Working on the Rattle fork (`rattle/`)

Because `rattle/` has the exact `$DANGER_FORK_ROOT/rattle/rattle` structure Danger expects, once a Rattle binary is built under `rattle/rattle/build/` Danger discovers it automatically from a checkout (and setting `DANGER_FORK_ROOT` to the repo root also works directly).

- **Build & test the CLI + LLVM backend (`mir-llvm`) together:**
  ```sh
  scripts/build-toolchain.sh --test
  ```
- **AnTT proof checker** (runs natively on macOS and Linux; or pass `--with-antt` above):
  ```sh
  cargo test --manifest-path rattle/antt/Cargo.toml
  ```
- **LLVM MIR backend (`mir-llvm`) alone**:
  ```sh
  cargo test --manifest-path rattle/rattle/tools/mir-llvm/Cargo.toml
  ```
- **Rattle compiler (Linux x86-64):**
  - Full bootstrap from source: see [`rattle/rattle/README.md`](rattle/rattle/README.md#building-from-source) and [`docs/rattle-fork.md`](docs/rattle-fork.md).
  - Fast incremental compiler rebuilds once you have a seed compiler:
    ```sh
    rattle/rattle/dev/fastloop.sh /path/to/rattle
    ```
- **Native ARM64 / Apple Silicon Rattle backend:**
  - Danger supports native Apple Silicon / ARM64 builds thanks to [`xymoxy/rattle`](https://github.com/xymoxy/rattle) (with ARM64 optimization passes by [`bthnmrgz`](https://github.com/bthnmrgz)). Point `RATTLE` and `RATTLE_SOURCES` at your built or unpacked `xymoxy/rattle` checkout and run `danger doctor --backend rattle-o3 --probe`.

## Working with AI agents

- Root [`AGENTS.md`](AGENTS.md) covers Danger's development workflow and invariants.
- [`rattle/skills/`](rattle/skills/) has dedicated skills for writing `.rt` (Rattle) and `.antt` (AnTT) code.

## Licensing and attribution

- Danger's own code (`crates/`, `examples/`, `proofs/`, `scripts/`, `docs/`) is Apache-2.0.
- `rattle/` is derived from Anthropic's [`anthropics/rattle`](https://github.com/anthropics/rattle) under Apache-2.0. If you modify an upstream file under `rattle/`, keep the upstream copyright header intact and include a modification notice per Apache-2.0 §4(b) (see [`rattle/CHANGES.md`](rattle/CHANGES.md)).
