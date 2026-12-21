# Working on Danger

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
- **Write first, build later** (per Jack, 2026-12-20). Danger and the fork are checked at compile
  time, so a build reports every error at once. Implement the whole change, code and proofs, by
  reading the code it touches, without building, proving or running anything on the build host
  along the way. Commit it to a side branch of its repo (`wip/<topic>` on the fork, pushed to
  `fork`), never to `fork danger`. Builds happen together, at an integration point the
  coordinator calls; then fix what the build reports. Benchmarks and model-checking runs that
  measure finished work are not builds and still run.
- **Keep the work fast** (per Jack, 2026-12-20). Time lost to a slow loop is a bug to fix now.
  - Iterate with `lane 40m dev/fastloop.sh ~/fastloop/trusted/rattle` from a checkout's `rattle/`
    (`~/BUILDING.md` on the build host); run the trusted bootstrap only before a push to
    `fork danger`.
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
  - `LANE_PRIORITY=high` puts a lane job ahead of normal waiters. Only the critical path to early
    adopters takes it: the fork's explorer and lowering reaching every example's expected verdict,
    and mir-llvm release builds at least as fast as `rustc -O` on gzippy and `bench/`.
  - A push to `fork danger` holds `~/push.lock` on the build host from the rebase onto
    `fork/danger` through the bootstrap to the push (`flock ~/push.lock lane --both ...`), so no
    other push lands between them and forces another bootstrap. Do everything else first.
    After the push, still holding the lock, run `trusted-promote CHECKOUT` on the bootstrapped
    checkout, so the fast loop's stage 0 accepts every syntax `fork/danger` has.
  - Never wait idle on a job: do the next step that doesn't need its result.
  - A step that is slow twice gets measured, and the time sink fixed, before a third run.
