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

## Run all seven workloads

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
