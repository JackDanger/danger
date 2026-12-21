# Comparing Danger, Rattle and rustc

For the headline comparison, run all three binaries on one x86-64 Linux host.
The Apple Silicon results in [native](native/README.md) and [agent](agent/)
are separate experiments. Rattle O3 emits x86-64, so emulation on a Mac
would confound compiler and CPU differences.

| Column | Source | Build |
|---|---|---|
| Danger | Native Rust emitted by the Danger CLI from the checked `.dg` | Danger's release rustc flags, edition 2021 and `-O` |
| Rattle | Handwritten `.rs` | Rattle O3 release through `scripts/rattle-build.sh`, unproved |
| rustc | The same handwritten `.rs` | `rustc --edition=2021 -O` |

This measures the cost of the source abstraction and the runtime together.
For a comparison of code generators on one input, see [the backend benchmarks](../docs/llvm-backend.md#benchmark-the-f2-gate).

## Run all eight workloads

The [eight-worker blocks workload](agent/blocks/README.md) measures CPU
utilization and scaling on runtime-assigned work. It was added after the
seven-workload comparison below.

Use an empty staging directory. On a Danger checkout with Cargo, run

```sh
python3 bench/compare.py stage target/compare
```

This checks both model granularities, emits the native programs and copies
the inputs and scripts into the staging directory. On the benchmark host,
set up the [Rattle toolchain](../docs/backends.md) and run the following in
that directory. If using a second machine, transfer the directory first.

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
34.799 ms. Counter also lost to rustc in this repeat. The headline table
keeps one Danger backend throughout.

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
