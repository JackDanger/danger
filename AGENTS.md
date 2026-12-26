# Working on Danger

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
