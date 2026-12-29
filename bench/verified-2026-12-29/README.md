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

## Verified LLVM loop unrolling on Intel and AMD

On the same x86-64-v3 inputs, raising LLVM 19's aggressive unroll threshold
to 400 for the O3 pre-link pass changed only `sieve_matmul` among the seven
programs. Its executable grew from 82,608 to 86,560 bytes. The compiler
emitted 128 `vpmulld` instructions instead of 24. A trial with 1024 at both
compile and link time hurt `alias_kernel` (798 ms against 239 ms over
18 Intel samples), so we discarded it.

Median elapsed milliseconds for the final comparison follow. The tuned
build led on all seven Intel medians and six AMD medians in this sample.
The AMD Collatz gaps were under 0.3%. Scheduling, memory traffic and
queue contention can move these timings by more than that.

| Program | Intel, tuned | Intel, rustc | AMD, tuned | AMD, rustc |
| --- | ---: | ---: | ---: | ---: |
| `collatz` | 377.409 | 404.592 | 560.722 | 562.173 |
| `collatz_wrapping` | 377.263 | 400.259 | 562.665 | 562.878 |
| `sieve_matmul` | 56.796 | 58.855 | 93.846 | 90.351 |
| `alias_kernel` | 247.053 | 306.717 | 533.236 | 585.033 |
| `mpmc_handwritten` | 567.946 | 604.765 | 961.780 | 981.962 |
| `word_frequency` | 157.757 | 225.806 | 218.216 | 306.118 |
| `generic_dispatch` | 256.707 | 347.180 | 456.769 | 627.220 |

The two hosts ran the same executables. We built on Intel with the toolchain
and flags above, using the default driver plus `-mllvm -unroll-threshold-aggressive=400`
when compiling the LLVM IR. All seven verdicts again recorded no axioms.
Verified MIR and LLVM IR were byte-identical to the prior default builds.
The [prior hashes](SHA256SUMS) apply to all `.default-run` and `.rustc`
executables. For the tuned build only `sieve_matmul` has a new SHA-256,
`e5bf3c250885d018b884c1c7337123c7358e3e62be134583a0e83fd05a9964ec`.
All stdout hashes matched [default.csv](default.csv).

- [Intel Core i9-14900K](unroll-intel.csv) used the quiet host and CPU set
  above. Six rounds each ran tuned, rustc, rustc, tuned in that order
  for each program. This gives twelve samples of each executable.
- [AMD EPYC 7282](unroll-epyc.csv) ran on a shared Linux host. After checking
  SHA-256 on the copied binaries, we alternated order for twelve pairs per
  program. Every six pairs we picked the four least busy cores over the
  preceding second, counting both hardware threads. For `sieve_matmul`
  we included the prior binary and ran all six orders eleven times. The
  AMD host rechecked the transferred MIR's digest and format with
  `mir-llvm emit --verified`. It had no proof kit to regenerate the verdicts.
- Both CSVs use `T` for tuned, `R` for rustc and `P` for prior in the order
  column. [A separate Intel sieve run](unroll-sieve.csv) cycled through all
  six orders in each of eleven quiet rounds. It records `narrow` for tuned
  and `default-run` for prior. Total median times were 56.536 ms prior,
  53.740 ms tuned and 53.808 ms for rustc. Matrix multiplication alone went
  from 4.986 to 3.096 ms. On AMD the corresponding total medians were
  97.752, 93.846 and 90.351 ms. Most of the remaining gap was in the sieve.

## Repeated checked Cargo builds on Apple M1 Pro

The [paired timings](contracts-warm.csv) use the two-library fixture in
`cargo_contracts_link_external_modules_and_workspace_members`. The base library
defines an increment and an array reader. The app calls the increment. Both
builds checked three contracts with Z3 5.5.0 and elided one projection.
The local macOS machine was shared with other builds.

Each round timed a fresh process for each command, reversing their order on
alternate rounds. Round -1 warmed the caches. The other twelve rounds give
these elapsed medians.

| Command | Median (ms) | Libraries rebuilt per invocation |
| --- | ---: | ---: |
| `build --release --contracts` at `c56319011` | 306.85 | 2 |
| Same command with a target directory per snapshot | 156.80 | 0 |
| `check --prove --json` with the updated compiler | 80.94 | 0 |

The cache still checks all proofs. It reuses Cargo outputs only for matching
source and manifest bytes. In a separate correctness test, changing the library
between two versions in the order A, A, B, A gave a separately compiled consumer
the values 11, 11, 22, 11 and rebuilt 2, 0, 2, 0 libraries. These samples
measure build time. They say nothing about the throughput of compiled code.

## Rechecking the LLVM driver

The revised driver and emitter rebuilt the same seven verified MIR inputs.
Six executables matched the hashes from the unroll experiment. The
`generic_dispatch` disassembly differed in the operand order of four
`vpmuludq` instructions. In [24 quiet Intel samples per build](generic-dispatch.csv)
the previous build took a median 218.924 ms, the revised build 220.145 ms,
and rustc 318.006 ms. The [same binaries on AMD](generic-epyc.csv)
took 448.698, 449.111 and 625.837 ms respectively over 24 samples each.
All outputs matched. Both tables above describe the earlier runs.

Clang 19 also linked the baseline AArch64 and Neoverse N1 targets.
The driver passes a processor name to `-mcpu` and keeps `-march=armv8-a`
for baseline runtime objects. Both builds ran under QEMU. The Neoverse N1
build of `generic_dispatch` had an axiom-free verdict and matched the x86-64
output. Emulation gives no native ARM runtime timings.

## Packed counts on x86-64-v3

At `1bf9a9599` the verified LLVM backend counted a byte mask four bytes
at a time. LLVM 19's in-loop reduction preference lets it sum 32 bytes
with `vpsadbw`. Applying this preference to every module also slowed
the unrelated integer folds in `generic_dispatch`. The driver only tries
it for a byte-slice filter count in a verified x86-64-v3 O3 LTO build.
It inspects the optimized bitcode and recompiles normally if it sees
another vector reduction or cannot recognize the widened mask. A 16-byte
tail can trigger that fallback. `scripts/test-llvm-cache.sh` exercises the
choice with real Clang and LLD. This costs a bitcode inspection and,
for rejected candidates, another pre-link compile. The fast backend and
the program's aliasing and atomic ordering rules are unchanged.

On the Intel build host we used release kit `763bc391cc2e4fae`, clang
19.1.7 and rustc 1.100.1. To repeat the build from the repository root
with the kit installed, choose a fresh output directory for each
revision. Set `run` to its absolute path and `suffix` to
`stock` at `1bf9a9599` or `full` for this change.

```bash
set -euo pipefail
unset DANGER_VERDICT_HINTS
export MIR_LLVM=$PWD/rattle/rattle/tools/mir-llvm
export RATTLE_KEEP_IR=1 RATTLE_VERDICTS="$run/records"
mkdir -p "$run/bin"
cargo build --release --manifest-path "$MIR_LLVM/Cargo.toml"
for n in sieve_matmul collatz collatz_wrapping alias_kernel generic_dispatch word_frequency mpmc_handwritten; do
  bash scripts/rattle-verdict.sh --llvm --release --target-cpu x86-64-v3 \
    "bench/$n.rs" "$run/bin/$n.$suffix"
  rustc --edition 2021 -O -C target-cpu=x86-64-v3 "bench/$n.rs" -o "$run/bin/$n.rustc"
  record=$(grep -l " $n --edition " "$run"/records/*/provenance)
  grep -qx 'axioms none' "$record"
  dir=${record%/provenance}
  test "$(sha256sum < "$dir/program.mir" | cut -c1-64)" = "${dir##*/}"
done
```

All seven verdicts in each build used no axioms. Verified MIR and input
LLVM IR matched byte for byte. Only the `sieve_matmul` executable changed.
[SHA-256 hashes](PACKED-SHA256SUMS) identify the sources, verified MIR,
tools, IR and binaries. We checked that both hosts ran identical binaries.
Every invocation completed successfully and printed the same nonempty
stdout for its program. Timings use the program's own elapsed milliseconds.
In the CSV order column, V means `.full`, P means `.stock`, R means `.rustc`.

- [Intel Core i9-14900K](packed-intel.csv) used 12 rounds under
  `scripts/bench-quiet.sh --bin`. Each round ran all seven programs on
  CPUs 0,2,4,6,8,10,12,14, in VR then RV order per pair. For the sieve
  it ran a triple and its reverse, rotating the first build each round.
  The host stalled during round nine and the next quiet check timed out.
  We kept all 18 pairs from that run and resumed for the final six pairs.
  Timings cover program execution, so the round’s 231 seconds of wall time
  include waits outside the intervals recorded by these programs.
- [AMD EPYC 7282](packed-epyc.csv) ran the same executables on a shared
  host. Every six pairs we selected the four least busy physical cores
  over one second, counting both hardware threads. We alternated VR and RV
  for 24 pairs per program. For the sieve we ran all six orders four times,
  then repeated that comparison twelve more times. The initial 24 triples
  favored rustc by 0.306 ms. All 96 are included.
- To replay a row, run each build in its recorded order with
  `taskset -c "$cpus" "$run/bin/$n.$suffix"`, comparing stdout and recording
  stderr separately. Scheduling and memory traffic can change the ranking.
  For example, a separate 20-pair AMD pilot with the queue confined to
  one L3 cache took 408.47 ms verified and 404.09 ms for rustc.

Median elapsed milliseconds follow. The AMD Collatz differences were
below 0.2%. A lead in these samples gives no guarantee on another run.

| Program | Intel verified | Intel rustc | AMD verified | AMD rustc |
| --- | ---: | ---: | ---: | ---: |
| `sieve_matmul` | 58.789 | 59.477 | 87.045 | 87.622 |
| `collatz` | 376.664 | 401.186 | 561.674 | 562.583 |
| `collatz_wrapping` | 375.959 | 402.468 | 562.103 | 562.421 |
| `alias_kernel` | 260.922 | 326.605 | 534.060 | 586.504 |
| `generic_dispatch` | 239.459 | 352.354 | 449.213 | 624.758 |
| `word_frequency` | 159.500 | 220.364 | 224.094 | 322.702 |
| `mpmc_handwritten` | 569.001 | 589.442 | 964.397 | 982.220 |

The prior `sieve_matmul` medians were 61.029 ms on Intel and 91.303 ms on AMD.

## Compiling the freestanding runtime

[Driver timings on the AMD EPYC 7282](runtime-epyc.csv) compare the
serial driver at `cff3c9db3` with four runtime compiler jobs. We used
Clang and LLD 19.1.1 on a shared Linux host. For each program we replayed
the same axiom-free verified MIR listed in [the manifest](PACKED-SHA256SUMS).
With a fixed output path the executable, LLVM IR, bitcode and all 31
runtime objects matched byte for byte. The CSV hashes the executable.

To repeat, build the release verdicts above. Save the `compile.sh --verified`
invocation and its reference and feature sidecars before the verdict
driver removes its temporary files. Replay that command with each driver,
`CPU=x86-64-v3 CLANG=clang-19 DANGER_JOBS=4`, the same release emitter and
a fixed output path. Time the replay including MIR hash validation, compilation,
linking and output inspection. Exclude proof generation and program execution.

We alternated order over four pairs for three programs. Median milliseconds
fell from 4,687 to 3,578 for `sieve_matmul`, 5,063 to 3,684 for
`generic_dispatch` and 5,187 to 4,177 for `mpmc_handwritten`. The remaining
four programs have one pair each for output checks. Use `DANGER_JOBS=1` to
run the new driver serially.
