# LLVM release verdicts on December 29, 2026

Two comparisons on Linux x86-64 (Intel Core i9-14900K) used the same seven
programs, the same baseline and the same rustc binaries. Both used the release
proof kit `763bc391cc2e4fae`, clang 19.1.7 and rustc 1.100.1. All three LLVM
builds produced byte-identical verified MIR for each program. Each verdict
recorded `axioms none`. This checks the program against the release kit. It
does not prove the LLVM translation or the accuracy of compiler sidecars.

| CSV | Candidate | Binary suffix in [SHA256SUMS](SHA256SUMS) |
| --- | --- | --- |
| [with-hints.csv](with-hints.csv) | Cold trap weights, target features and inline hints | `.candidate-run` |
| [default.csv](default.csv) | Cold trap weights and target features, with inline hints disabled | `.default-run` |

The baseline (`.llvm-release`) used `a546c1c28`. The candidate compiler in
both runs was the same. The first driver unconditionally passed available
inline hints, while the second left `DANGER_VERDICT_HINTS` unset. The
`.rustc` build used `rustc --edition 2021 -O -C target-cpu=x86-64-v3`.
Each LLVM build used `scripts/rattle-verdict.sh --llvm --release --target-cpu x86-64-v3`.
The hashes identify the inputs, tools, verified MIR and measured executables.

Each comparison ran 11 interleaved rounds with `scripts/bench-quiet.sh --bin`.
One runner for each build selected the named benchmark and saved its output
and timing log. Each round ran on CPUs 0,2,4,6,8,10,12,14 after a five-second
quiet check. Each row uses the programs' own reported elapsed milliseconds,
excluding runner and process startup. For every benchmark, stdout matched
byte for byte across all runs. The last column records its SHA-256.

## Median elapsed milliseconds

| Program | Prior | With hints | rustc | Prior, rerun | Default | rustc, rerun |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 374.92 | 375.90 | 403.79 | 375.64 | 375.82 | 400.38 |
| `collatz_wrapping` | 375.54 | 375.80 | 401.53 | 374.82 | 374.69 | 402.53 |
| `sieve_matmul` | 55.92 | 56.57 | 57.35 | 55.41 | 55.60 | 52.59 |
| `alias_kernel` | 253.88 | 328.83 | 316.80 | 243.04 | 248.02 | 323.70 |
| `mpmc_handwritten` | 576.89 | 570.51 | 561.60 | 571.86 | 549.69 | 571.28 |
| `word_frequency` | 124.39 | 120.69 | 189.60 | 117.36 | 119.41 | 180.45 |
| `generic_dispatch` | 224.89 | 224.39 | 324.00 | 236.47 | 227.14 | 328.36 |

With hints enabled, `alias_kernel` lost ground to rustc and the prior
backend. Its four kernels request `#[inline(never)]`. The driver therefore
leaves inline hints opt-in. In the second run the default beat rustc on
six of seven medians. Both the prior and default versions missed
`sieve_matmul`. Its samples vary considerably, so the measurements
do not establish a stable ordering for that workload.
