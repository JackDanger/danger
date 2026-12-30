# Comparing Danger, Rattle and rustc

For real application timings, see [gzippy at one, four and eight workers](gzippy-2026-12-21/README.md).
That experiment measures the scheduler changes and compares all three backends.

## Compare verified LLVM release builds with rustc

With a Linux x86-64 build host configured as in [CONTRIBUTING.md](../CONTRIBUTING.md),
set `MIR_LLVM` on that host to the built backend under test. Run

```sh
scripts/bench-quiet.sh --verified
scripts/bench-quiet.sh --verified --report-only
```

The first command builds the [seven release benchmarks](../docs/llvm-backend.md)
through `rattle-verdict.sh --llvm --release` with the release proof kit and through
`rustc -O`, both targeting x86-64-v3. It checks the kit reports no axioms. For
a smaller run, pass one or more files such as `bench/generic_dispatch.rs`. The
second command rereads local samples, with the same file list and round count.

Each round measures the time the program reports. Any nonzero exit, missing
sample, differing stdout or median slower than rustc fails the command.
`target/bench-quiet/verified` holds the samples, build logs, provenance,
source and binary hashes and `times.csv`. The [December 29 comparison](verified-2026-12-29/)
also includes a third column for the prior backend.

## Check a gzippy build for regressions

Build the same [gzippy port](../docs/gzippy-port.md#run-the-current-port)
with Cargo, stock Danger and the two alternate backends. Supply the four
executables and an uncompressed input to [gzippy.py](gzippy.py).

```sh
python3 bench/gzippy.py --source silesia.tar --csv results.csv \
  --binary cargo=./gzippy-cargo --binary danger=./gzippy-danger \
  --binary rattle=./gzippy-rattle-o3 --binary llvm=./gzippy-llvm \
  --workers 1,4,8 --levels 1,6,d --rounds 12
```

Each row compares one input, operation and worker count. The command exits
with a failure if stock Danger's median exceeds either Cargo's or Rattle
O3's in any case. Use `--candidate llvm` to test LLVM against both.
Identical executable hashes share one measurement and count as a tie.
Choose a fresh output path for each run.

Levels 0 through 12 select compression. `d` decodes a reference made with
`gzip -6 -n`. For each case the script checks the first compression by
decompressing it with Python. It checks every subsequent output byte for
byte by SHA-256, including the warmup for each distinct executable. A
different stream fails the comparison even if it would also be valid gzip.
Each measured process writes to a temporary file. The timer includes
process start and those writes and stops before validation. Allow space
for a compressed copy and the largest output. Run order rotates through
all positions, then reshuffles. An incomplete run produces no CSV.

## Compare the modeled workloads

For the headline comparison, run all four binaries on one x86-64 Linux host.
The Apple Silicon results in [native](native/README.md) and [agent](agent/)
are separate experiments. Upstream Rattle O3 emits x86-64. The ARM64 port
uses a different backend.

| Column | Source | Build |
|---|---|---|
| Danger | Checked `.dg` | `danger build --release` with the default backend |
| Danger via Rattle O3 (`dgo3`) | Same Rust emitted by Danger | Unproved Rattle O3 release |
| Rattle | Handwritten `.rs` | Rattle O3 release through `scripts/rattle-build.sh`, unproved |
| rustc | The same handwritten `.rs` | `rustc --edition=2021 -O` |

This measures the cost of the source abstraction and the runtime together.
For a comparison of code generators on one input, see [the backend benchmarks](../docs/llvm-backend.md#benchmarks).

## December 21, 2026

Danger `e7ef6b1`, upstream Rattle `3237c1496` and rustc 1.100.1
(`20ddd0171`, LLVM 23.1.5) compiled the programs for x86-64 Linux. All
eight models passed their expected outcomes in coarse and fine mode.
Both Rattle columns use `--unproved` for code generation. The timing
excludes model checking, proof generation and compilation. The
[32 executable hashes](epyc-2026-12-21/binaries.sha256) identify the
binaries used in this run.

The host was a shared AMD EPYC 7282 with 16 physical cores. Timings
include process startup. The harness randomized process order within
each round (seed 73), discarded three warmups, checked every output and
recorded 101 measured rounds. The two-core runs used the same binaries.
Other workloads were active, so medians and outliers can move between
runs. All 30 Danger medians beat both baselines in this sample.

| Physical CPUs | Last-level cache | Elapsed milliseconds | CPU seconds / elapsed seconds |
|---|---|---|---|
| 0, 1 | Shared | [Seven workloads](epyc-2026-12-21/same.csv) | [CPU use](epyc-2026-12-21/same-cpu.csv) |
| 3, 4 | Separate | [Seven workloads](epyc-2026-12-21/cross.csv) | [CPU use](epyc-2026-12-21/cross-cpu.csv) |
| 1, 3–6, 9, 11, 15 | Four caches | [Eight-worker blocks](epyc-2026-12-21/blocks.csv) | [CPU use](epyc-2026-12-21/blocks-cpu.csv) |

The eight-worker programs used median CPU equivalents of 6.54 for Danger
via rustc, 7.49 via Rattle O3, 7.87 for handwritten Rattle and 7.78 for
handwritten rustc.

### Summary

Danger's build is **1.4×–4× faster than `rustc`** on the five programs that still do their work at run time, and **20×–58× faster** on the three where the compiler removes it. The last column says which is which.

Median **milliseconds per run** on an Intel Core i9-14900K and an AMD EPYC 7282. Lower is faster. The Rust builds used rustc 1.100.1.

| Workload | Intel Danger | Rattle | rustc | AMD Danger | Rattle | rustc | What the measured build did |
|---|---:|---:|---:|---:|---:|---:|---|
| [Shared counter](agent/counter/counter.dg) | _0.79_ | 57.20 | 45.77 | _1.16_ | 42.89 | 42.12 | **Removes the work:** each worker adds once |
| [Peterson’s lock](../examples/peterson.dg) | _34.04_ | 39.38 | 50.98 | _19.69_ | 27.81 | 34.73 | Same work, better polling |
| [Single-slot handoff](agent/handoff/handoff.dg) | _28.11_ | 28.78 | 39.21 | _23.18_ | 23.24 | 36.94 | Same transfers, one atomic word instead of two |
| [Fixed-input checksum](agent/checksum/checksum.dg) | _0.78_ | 34.81 | 35.21 | _1.14_ | 26.50 | 27.63 | **Removes the work:** computed at compile time |
| [Self-delivery](native/inbox.dg) | _4.59_ | 9.92 | 12.31 | _7.91_ | 11.21 | 14.60 | Same deliveries, without the queue or its allocations |
| [Two-thread stream](native/stream.dg) | _1.71_ | 5.00 | 5.08 | _2.67_ | 4.99 | 10.76 | Same digest, sends batched |
| [Single-owner mutex](native/ordinary_lock.dg) | _0.73_ | 24.83 | 25.07 | _1.12_ | 22.79 | 24.31 | **Removes the work:** locks once, not per iteration |
| [Eight workers, runtime inputs](agent/blocks/blocks.dg) | — | — | — | _24.20_ | 83.18 | 85.08 | Same work, eight keys at a time |

The first seven workloads ran on two cores sharing an L3 cache. The last used eight physical cores across four L3 caches.

Danger can [combine unobserved increments](../PROTOTYPE.md#unobserved-increments), [compute a fixed checksum at compile time](../PROTOTYPE.md#closed-scalar-folds), and [store a readiness flag and a bounded payload in one atomic word](../PROTOTYPE.md#a-single-reusable-slot). In the eight-worker case, workers claim blocks at runtime. The rewrites that remove work match specific shapes: a counter that adds 2, or a second counter beside the first, keeps its loop today. Since the December 21 run, the compiler has learned to publish the handoff once and to send only the stream's first message, so a new measurement of those two would also count removed work. These are unproved builds, and the results cover the measured programs and machines.

### Separate L3 caches, median milliseconds

| Workload | Danger via rustc | Danger via Rattle O3 | Rattle O3 | rustc -O |
|---|---:|---:|---:|---:|
| Shared counter | 1.54 | 0.73 | 41.73 | 41.79 |
| Peterson’s lock | 76.12 | 70.58 | 101.54 | 195.55 |
| Single-slot handoff | 82.05 | 77.76 | 103.25 | 175.49 |
| Fixed-input checksum | 1.60 | 0.75 | 27.00 | 27.86 |
| Self-delivery | 8.31 | 6.63 | 11.37 | 15.31 |
| Two-thread stream | 5.47 | 3.46 | 8.29 | 13.77 |
| Single-owner mutex | 1.38 | 1.01 | 22.92 | 24.60 |

Earlier [shared-cache](epyc-2026-12-21/old-same.csv) and
[separate-cache](epyc-2026-12-21/old-cross.csv) samples exposed losses
on the two synchronization workloads. All 16 handwritten binaries were
byte-identical across builds. On separate caches, Peterson went from
107.06 and 100.69 ms to 76.12 and 70.58 ms with bounded polling backoff.
On shared cache, handoff went from 23.44 and 26.20 ms to 12.86 and
11.40 ms after [packing the slot](../PROTOTYPE.md#a-single-reusable-slot).
Both workers still run. The broken branch keeps its original stores.
The runs used the same source programs, with compiler changes between them.

To reproduce the placements on the same topology, use the build steps
below with `--with-danger-o3`, then run from the staging directory.

```sh
tasks="counter peterson handoff checksum inbox stream ordinary_lock"
for pair in 0,1 3,4; do
  nice -n 19 taskset -c "$pair" python3 compare.py measure . --tasks $tasks \
    --with-danger-o3 --warmups 3 --rounds 101 --seed 73 \
    --csv "time-$pair.csv" --cpu-csv "cpu-$pair.csv"
done
nice -n 19 taskset -c 1,3-6,9,11,15 python3 compare.py measure . --tasks blocks \
  --with-danger-o3 --warmups 3 --rounds 101 --seed 73 \
  --csv blocks.csv --cpu-csv blocks-cpu.csv
```

## Run all eight workloads

The [eight-worker blocks workload](agent/blocks/README.md) measures CPU
utilization and scaling on runtime-assigned work. It was added after the
seven-workload comparison below.

Use an empty staging directory. On a Danger checkout with Cargo, run

```sh
python3 bench/compare.py stage target/compare
```

This checks both model granularities, emits Rust for the optional Rattle O3
comparison and copies the models, Rust baselines and scripts into the
staging directory. Transfer that directory if using a second machine.
On the benchmark host, install the same version of Danger and set up the
[Rattle toolchain](../docs/backends.md). Run the following in the staging
directory. Pass `--cli /path/to/danger` to `build` to use a specific CLI.

```sh
python3 compare.py build .
python3 compare.py measure . --rounds 100 --csv comparison.csv
```

To include Danger compiled through Rattle O3, add `--with-danger-o3` to
both `build` and `measure`. With a quiet host, add the same flag to
`scripts/bench-quiet.sh --compare-dir`. The parity check compares each
Danger backend against both handwritten baselines.

Each build has its own log. A failed build stops the comparison. Each round
shuffles the binaries, checks every process's output, and records elapsed
milliseconds including process launch. The first three rounds are warmups.
For a subset, pass the same `--tasks stream ordinary_lock` to all three steps.

For the dedicated build host, use the host's build lane for the build step.
With `DANGER_BUILD_HOST` configured, replace the measurement step with

```sh
scripts/bench-quiet.sh --compare-dir /absolute/path/on/host --rounds 11
```

This reserves the performance cores, waits for quiet before each round and
writes `target/bench-quiet/compare.csv` locally. Pass task names as positional
arguments after the options to select a subset.

## Linux measurements

[Before](linux-before.csv) at `3e9c5f6` and [after](linux.csv) at `9d14760`
are separate sessions. Each CSV row is a shuffled round with one observation
per binary in milliseconds. Each session used three warmups followed by 31
timed rounds (seed 42). On the shared Intel Core i9-14900K Linux host we ran
`taskset -c 25-28 python3 compare.py measure . --rounds 31 --csv results.csv`
on efficiency cores because the performance cores were busy. These are
exploratory results. The middle half of Rattle's Peterson samples ranged from
29.15 to 46.43 ms in the second run, and its median moved from 48.07 to
32.81 ms between runs with unchanged source.

Danger emitted Rust from each checked model. Both that output and the
handwritten Rust used rustc 1.100.1 with `--edition=2021 -O -C strip=debuginfo`.
Rattle O3 used the same handwritten sources, with the fork checkout at
`907d34a8727cd73196bc1e7ab1da11c6ba651e2d` and compiler SHA-256
`94ed064fafad8029612c8c90b687648165ed3eb46f1b0d9bcb7c058a886d588d`.
The stream change preserves the sender ID. The model's lack of selective
receives and timeouts permits a blocking FIFO. Rust programmers can choose
that same data structure directly.

A [51-round follow-up](linux-contention.csv) used the same binaries and cores
with `--tasks peterson counter --rounds 51 --seed 74`. In Danger, Rattle,
rustc order, Peterson took 55.29, 42.51 and 50.55 ms. The counter took
44.63, 57.48 and 45.86 ms. Danger and rustc traded places on the counter.
Peterson remained slower in Danger. Its x86-64 worker loop contains atomic
exchanges and polling loads with no runtime call in the spin loop. The timing
difference remains unexplained.

### Checking both baselines

The [61-round comparison](linux-poll.csv) used the polling change in
`ad7997b`, the same host, flags and warmups, and seed 42. The x86-64 worker
loops use one PAUSE after all probes fail. In a separate 41-round experiment
zero, one, two, four and eight pauses took 54.91, 31.62, 34.81, 46.46 and
71.12 ms respectively. Rattle took 49.45 ms and rustc took 50.57 ms.

A [31-round follow-up](linux-backends.csv) added a fourth binary per workload
(seed 44). The `dgrattle` column uses the same emitted Danger source with
Rattle O3. This brought checksum from 35.258 to 34.865 ms, behind Rattle's
34.799 ms. Counter also lost to rustc in this repeat. These observations refer to the earlier compiler revision.

Both `compare.py measure` and `bench-quiet.sh --compare-dir` save the CSV
then exit nonzero if any Danger median exceeds either baseline. Exact ties
pass. This is a strict measurement check. Noise alone can trigger a failure.
Repeat on an isolated host before attributing small differences to codegen.
Recheck an existing three-way file with `python3 bench/parity.py bench/linux-poll.csv`.

## Two-host comparison

At `961ae08`, 21 binaries were built once on x86-64 Linux and run on
both shared machines. Each run had three warmup rounds and 101 measured
rounds. The toolchains and build flags are listed under Linux measurements.
Check each CSV with `python3 bench/parity.py PATH`.

| Raw samples | Processor | CPU affinity | Seed |
|---|---|---|---|
| [Intel](intel.csv) | Core i9-14900K | 25–28 | 42 |
| [AMD](epyc.csv) | EPYC 7282 | 1–2, nice 19 | 73 |

Both runs passed the median check. A median win does not guarantee a win
on an arbitrary invocation. For example, the AMD handoff finished ahead
of both baselines in 53 of 101 rounds. The clock includes process startup.
These shared-host runs are separate from the isolated performance-core suite.

The [Intel](linux-reductions.csv) and [AMD](epyc-before.csv) runs immediately
before the last change used one spin hint and individual channel sends.
The AMD stream took 13.31 ms and Peterson took 28.93 ms. Publishing finite
send sequences in chunks and using two spin hints cut those to 2.67 and
19.69 ms. Intel Peterson rose from 31.60 to 34.04 ms with two hints.

For the [earlier runtime checksum](linux-poll.csv), Danger took 35.23 ms,
Rattle 34.81 ms and rustc 35.20 ms on Intel. A 20-step diagnostic measured
0.647, 0.283 and 0.627 ms respectively, suggesting much of the gap came
from startup. The current fixed-input program moves the pure scalar fold
to compilation. The native compiler front end took 111.3 ms on an M1 Pro
after parallelizing the evaluation and inlining arithmetic. Build time is
excluded from all execution medians. For a one-off run this trade can cost
more than running the original loop. The [lowering notes](../PROTOTYPE.md)
cover eligibility, changed scheduling and proof assumptions.
