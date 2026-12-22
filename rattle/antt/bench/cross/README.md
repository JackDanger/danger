# Cross-system comparison: AnTT against smalltt, Agda, Lean 4 and cctt

Scripts and transcriptions for running András Kovács's [smalltt benchmark programs](https://github.com/AndrasKovacs/smalltt#benchmarks)
and cctt's negPath benchmark on AnTT and on the other systems, on one machine, as fresh processes,
plus antt-only rows on this tree's real code for comparing AnTT with itself over time (`real.sh`).
Not part of the gate. `../README.md` has the table of results. This directory is
what reproduces them.

What is here:

- `conv_eval.prelude.core.antt` — smalltt's `bench/conv_eval` (Church naturals and complete
  Church binary trees) in the core format, every argument explicit, universe levels as in the
  Lean version of the file, terms as in smalltt's and Agda's (the η-short `mul`; see the file's
  header).
- `gen.py SMALLTT_BENCH_DIR OUT` — writes `OUT/{antt,lean,agda,smalltt}/`: `base.*` (the prelude
  alone), one file per test case (prelude + that one definition), and `antt/all.core.antt` (every
  case in one file, for `antt check --timings`). Keep `OUT` outside the AnTT source tree — the
  crate's tests load every `*.antt` under `fixtures/` and `bench/`. The Lean, Agda and smalltt
  preludes are Kovács's own files cut at their first test section; the NatConv and TreeConv test
  lines are his (commented out in the Lean and Agda files, live in smalltt's, minus the timing
  annotation); ForceTree is decided by conversion against `true` in AnTT, smalltt (his was an
  `[nftime]` normalization) and Agda (his `toIBool` line), and by `decide +kernel` in Lean (his
  was `#reduce`), with `forcetN_rfl` the `rfl` spelling, which also runs the elaborator's check and
  takes minutes, so `run.sh` runs it only when named. Cases: `convn{1M,5M,10M}` (NatConv),
  `convt{15…23}` (TreeConv), `forcet{15…23}` (ForceTree). Mind that Lean's
  NatConv/TreeConv lines (`def … := crefl`) time its elaborator — its kernel decides both by lazy
  unfolding in milliseconds. The meta-variable rows (TreeConvM) still wait for the elaborator's unsolved-meta
  conversion; `asymptotics` and the `stlc_small`/`stlc_lessimpl` files are `gen_elab.py`'s, below.
- `gen_negpath.py ANTT_BENCH_DIR CCTT_DIR OUT` — cctt's negPath (coerce `true` through the n-fold
  composite of the univalence path of `not`) at n = 10³…10⁶ for AnTT (prelude of
  `../negpath.core.antt`, decimal numerals, an `nf` and a conversion spelling), cctt (files written
  into its `tests/bench/`, which they import from; `nf`, bare elaboration and conversion
  spellings) and cubical Agda (cctt's `agda/BoolBench.agda` against the cubical library, with an
  `.agda-lib` beside it).
- `gen_elab.py SMALLTT_BENCH_DIR OUT` — the elaboration benchmarks, for AnTT's surface language:
  smalltt's `stlc_small` and `stlc_lessimpl` as one copy and at 5k and 10k lines (96/192 and
  40/80 copies of `stlc_small.antt.block` / `stlc_lessimpl.antt.block`, AnTT transcriptions with
  binder types written, his Lean files' universe levels and every definition an `abbrev`, so that it
  unfolds as in the other systems); `asymptotics`' vecTest (960 nested
  conses) and depth series of its two sharing tests, pairTest and idTest, up to smalltt's
  sizes — AnTT's `asymptotics` prelude has the shape of his Lean file (the vector
  algebra takes its length index explicitly, `Pair` is level-polymorphic) because AnTT has no
  implicit function types, and the test terms are `let`-bound in a definition of type `Unit`
  because AnTT has no signature-less definitions; Kovács's Lean, Agda and smalltt files are copied
  in unchanged (smalltt's asymptotics cut to one test per file), plus a one-declaration `base.*`
  per system. `run.sh` runs this directory like the
  conv_eval one (a case is a whole file here). Not generated: `stlc` proper, whose algebras
  contain implicit function types, which AnTT does not have by design.
- `run.sh CASE_DIR OUT.tsv REPS [case…]` and `run_negpath.sh CASE_DIR CCTT_BENCH_DIR OUT.tsv REPS
  [n…]` — run every (system, case) REPS times round-robin as fresh processes under `/usr/bin/time`
  and `timeout`, systems given by `ANTT= LEAN= AGDA= SMALLTT= CCTT=` (absolute paths; `SMALLTT` is a
  `smalltt-load.sh` below); one TSV row per process: wall, user, sys, peak RSS, exit status, the
  machine's 1-minute load, and the system's own timing line when it prints one. Relative paths
  for the directories and the TSV are fine. Knobs: `TIMEOUT` (seconds per process, default 600),
  `LEAN_FLAGS` (e.g. `--tstack=16000000`: Lean's default thread stack overflows on NatConv),
  `AGDA_FLAGS` and `ANTT_FLAGS` (default `--no-cache --step-limit 1000000000000`: the larger cases are tens to
  hundreds of millions of kernel steps, many of them past AnTT's default limit of fifty million per task), `MEMCAP_GB=N` (run each process under `rsscap.sh`), and for negPath `AGDA_MAX_N`
  (default 10⁶; cubical Agda takes 10 s at 10³ and half an hour at 10⁴) and `CCTT_CONV_MAX_N`
  (default 10⁴, where cctt's conversion spelling already takes a minute and ≈60 GB; lower it or
  set `MEMCAP_GB` on a smaller machine). Agda's interface file for the case is deleted before each
  Agda run. The `system` column is the runner's fixed name for each binary; to compare two builds
  of one system (a bigger-stack AnTT, smalltt on one core) run them into separate TSVs and rename
  that column (e.g. `sed -i 's/^antt\t/antt-big\t/'`) before summarizing together.
- `real.sh ANTT_BIN OUT.tsv REPS [LABEL]` — the table's **realistic-code rows**, AnTT only: `antt check
  -j 1` on this tree's surface library (`lib/`), on the cubical port's `Cubical/Hits/S1/Base` and on
  `port/collections`' `Finset` (each port module inside its project, so with the
  modules it imports, in one session), as fresh processes in `run.sh`'s TSV format with cases
  `real-lib`, `real-cubical-S1Base`, `real-collections-Finset` and `LABEL` (default `antt`; use
  the commit) in the system column. The other systems have no counterpart for these files, so
  these rows compare AnTT with itself across commits — label each build (default label
  `antt-real`) and concatenate the TSVs. The conversion and elaboration rows above are synthetic
  and do not exercise what real code spends its time on (universe-polymorphic unfolding, interval
  substitutions, the ports' definitions). `ANTT_ROOT` points the script at
  another checkout's files (default: this tree); `ANTT_FLAGS`, `MEMCAP_GB` and `TIMEOUT` as for
  `run.sh`.
- `smalltt-load.sh FILE [RTS options]` — what `SMALLTT=` points at, with `SMALLTT_BIN` exported:
  smalltt is interactive only, so this pipes `:l FILE` to it and exits 0 iff the file elaborated;
  extra arguments reach smalltt (`+RTS -N1 -RTS` for a one-core control).
- `rsscap.sh GB CMD…` — kill CMD's process tree if its resident memory passes GB (exit 137). An
  address-space rlimit does not work for these runtimes (GHC reserves 1 TB, Lean a stack per
  thread), hence a /proc poller.
- `summarize.py OUT.tsv…` — medians, ranges, failures as markdown; the per-definition cost is
  median(case) − median(base) per system, each case matched to its own runner's base, so both
  runners' TSVs can be passed at once.

Why subtraction of whole processes rather than each system's profiler: it is the one measurement
every system supports identically, it includes everything a user waits for when that definition
is added, and start-up, library loading and the prelude cancel. Each system's own breakdown
(`antt check --timings`, `lean --profile`, smalltt's `elabtime` lines, cctt's "elaboration time" /
"Normalized in") is worth recording beside it where it says something the subtraction cannot —
`lean --profile` is how the elaborator/kernel split above was found.
