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
scripts/test.sh
./danger demo
./danger check examples/peterson.dg
```

`scripts/test.sh` runs what `cargo test` runs, with its parts side by side, and prints only what
fails. It needs `z3` and `go` on `PATH`. A part that already passed with the same files, tools and
settings is not run again, unless you ask with `--again`. While you work on one thing, ask for less:

| You changed | Run |
|---|---|
| The prover (`crates/dangerc/src/formal/control/`) | `scripts/test-part.sh prover` |
| Anything else in `crates/dangerc/src/` | `cargo test -p dangerc --bins -- <module>` |
| A command's output | `cargo test -p dangerc --test <file in crates/dangerc/tests/>` |
| The explorer (`crates/danger-rt/`) | `cargo test -p danger-rt` |

What Z3 answered is kept in `target/shared`, so the second run of a prover test is much faster than
the first. `DANGER_PROVE_ANSWERS=off` asks Z3 again.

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

- Root [`AGENTS.md`](AGENTS.md) teaches agents to use the language. The rules for changing Danger are [below](#rules-for-every-change).
- [`rattle/skills/`](rattle/skills/) has dedicated skills for writing `.rt` (Rattle) and `.antt` (AnTT) code.

## Rules for every change

These bind people and agents.

- **Read [FEATURE_REQUESTS.md](FEATURE_REQUESTS.md) before you start, and add to it when you finish**
  (per Jack, 2026-12-26). This applies to every agent.
  - Its invariants bind every change: very fast to use, a fast build under 100 ms, a
    hyper-optimized release build that is itself reasonably fast, a strict superset of Rust and
    Rattle, and every architecture eventually.
  - When a feature works but could be more powerful, faster or easier to use, record how, in the
    same push. Delete an entry in the commit that ships it.
- **Unsure whether part of the language works? Prove it, don't argue it** (per Jack, 2026-12-19).
  - Write a proof in a proof language and run it.
  - Proofs live in `proofs/` (see its README); cite them from the design documents.
  - A claim that rests on outside behavior, such as what LLVM emits or what hardware does, gets
    the outside fact checked by running the tool, and the consequence proved.
- **Every example states its expected verdicts in `expect` lines.** `scripts/verify.sh` checks
  them in both atomicity modes.
- **A release binary's run-time speed is never traded away** (per Jack, 2026-12-20). Compromise a
  little on anything else, including compile-time and proof guarantees, before a release build
  runs slower than `rustc -O` on the same program. Keep every guarantee that costs the release
  binary nothing.
- **Trunk-based development with tight feedback loops** (per Jack, 2026-12-20). Nobody relies on
  Danger yet and git makes going backward cheap, so do not maintain `wip/*` branch queues,
  `wip/integration` triage choreography, or heavy CI gates on every change.
  - Work directly on the trunk branch (`main`, with the Rattle fork living in `rattle/`). Use
    short-lived branches only for speculative experiments we may throw away.
  - Pull `--rebase` from `origin main` frequently and push straight to `origin main` after each
    commit; nobody else rewrites what we push, so a fast local loop keeps rebase conflicts tiny.
  - When editing `.rt` or `.antt` files under `rattle/`, read `rattle/skills/rattle/SKILL.md` and
    `rattle/skills/antt/SKILL.md` first.
  - Iterate in seconds, not hours: implement and run features end-to-end (`--unproved` while
    iterating) against real targets (`gzippy`, `bench/`, examples) before investing in formal
    proofs. Once the design and speed are right, write proofs with direct `antt` feedback on the
    module being proved.
  - Use both machines: run Rust builds/tests (`danger`, `mir-llvm`, local native `antt` proof
    checks, `scripts/verify.sh`) directly on this laptop, and use CT 222 (`diligence`) for x86-64
    Linux `rattle` fast-loop builds (`dev/fastloop.sh`), Linux differential tests, explorer runs,
    and Linux x86-64 benchmarks.
- **Keep the work fast** (per Jack, 2026-12-20). Time lost to a slow loop is a bug to fix now.
  - Iterate with `lane 40m dev/fastloop.sh ~/fastloop/trusted/rattle` (or `dev/seed.sh` when stage 0
    lacks new syntax/lang items) from a checkout's `rattle/` (`~/BUILDING.md` on the build host).
    Run `./bootstrap.sh` only when updating the stage-0 seed or stamping a milestone—never as a
    per-commit gate.
  - Runs under 2 GB, such as proof checks, explorer batches and bisects over a built compiler,
    take `light`, which pins them to the efficiency cores: CPUs 0-15 are kept for
    `scripts/bench-quiet.sh`.
  - Install a script on the host by writing a new file and `mv`-ing it into place: bash reads a
    running script as it goes.
  - The repository's scripts and `danger` name no host and no host path; each reads it from the
    environment. Here the build host is CT 222 on diligence, as `builder`, with the fork's
    toolchain under `~/dg`, so export, before any script that runs there:
    ```
    export DANGER_BUILD_HOST="ssh -o BatchMode=yes diligence \"pct exec 222 -- su - builder -c 'DANGER_FORK_ROOT=~/dg DANGER_LIMIT=~/bin/light DANGER_LANE=~/bin/lane DANGER_HEAVY_LOCK=~/heavy.lock DANGER_QUIET_LANE=~/bin/lane\\ --all BAZEL=~/bin/bazel bash -s'\""
    ```
    The fast loop's checkout is `~/f2`, so `scripts/fork-model.sh` and `scripts/fork-native.sh` take
    `RATTLE='$HOME/f2/rattle/build/fast/rattle' RATTLE_SOURCES='$HOME/f2/rattle'`. The trusted
    checkout is `~/rattle`, so `scripts/rattle-proof-kit.sh` and `scripts/release.sh` take
    `RATTLE_SOURCES=~/rattle/rattle`. `scripts/programs.sh` takes
    `RATTLE_CHECKOUT=/home/bixby/danger-work/rattle`.
  - Every job on the build host runs under `~/bin/lane` (`lane --help`). `lane --both` is only for
    bootstraps and runs over 10 GB; it leaves lane 3 free for 10 GB jobs. `lane --all` takes every
    lane, and only `scripts/bench-quiet.sh` uses it. Lanes serve waiters in arrival order
    (`lane queue`), so a lane job ends within an hour: a longer run that fits in memory, such as
    model checking, Miri or a sweep, takes `MEMORY_MAX=6G light` instead.
  - Never wait idle on a job: do the next step that doesn't need its result.
  - A step that is slow twice gets measured, and the time sink fixed, before a third run.

## Licensing and attribution

- Danger's own code (`crates/`, `examples/`, `proofs/`, `scripts/`, `docs/`) is Apache-2.0.
- `rattle/` is derived from Anthropic's [`anthropics/rattle`](https://github.com/anthropics/rattle) under Apache-2.0. If you modify an upstream file under `rattle/`, keep the upstream copyright header intact and include a modification notice per Apache-2.0 §4(b) (see [`rattle/CHANGES.md`](rattle/CHANGES.md)).
