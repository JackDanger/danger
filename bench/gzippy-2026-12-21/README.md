# How worker count changes gzippy’s speedup

On eight AMD EPYC 7282 cores, the gzippy port built with Danger LLVM
used **13.8% less time for level 1, 12.7% less for level 6 and 28.8% less
for the reference decode** than the same branch before the scheduler
rewrite. That last result is specific to the gzip stream and worker count.
At one worker the decode times were within 2 ms of one another.

## Cargo versus Danger

On the [same gzippy commit](https://github.com/JackDanger/gzippy/tree/6117fc04),
`cargo build --release` and `danger build --release` both use Cargo
and rustc. Both include the scheduling improvements. On the M1 Pro,
independent builds produced the same executable byte for byte.
The [Linux comparison](https://github.com/JackDanger/gzippy/blob/6117fc04/danger/measurements/scheduler/README.md#end-to-end)
also found identical executables with the default commands.

### Running gzippy on Linux

In [24 rounds with eight workers](workers-8.csv), how much did
switching the backend change elapsed time? The percentages compare
median times with Cargo on the updated source. Negative means faster.

| Operation | Rattle O3 time vs Cargo | Danger LLVM time vs Cargo | LLVM wins |
|---|---:|---:|---:|
| Compression, level 1 | −2.9% | −7.2% | 19/24 |
| Compression, level 6 | +33.6% | +3.9% | 3/24 |
| Reference decode | −18.1% | −29.4% | 24/24 |

The alternate builds used `--backend rattle-o3` or `--backend llvm`,
the port's replacement libraries and `--unproved`. The LLVM build also
targets x86-64-v3. In an [earlier run](https://github.com/JackDanger/gzippy/blob/6117fc04/danger/measurements/scheduler/README.md#end-to-end)
that targeted x86-64-v3 with rustc too, the reference decode took
221.10 ms with rustc and 186.54 ms with Danger LLVM, a 15.6% saving.

### Building gzippy on macOS

| [Median command time](build-macos.csv) | Cargo | Default Danger | Pairs |
|---|---:|---:|---:|
| Clean release build | 59.2 s | 57.8 s | 4 |
| Unchanged release build | 66.4 ms | 69.0 ms | 60 |

All 128 commands yielded the same 1,727,696-byte executable.
Clean times ranged from 56.1 to 64.3 seconds for Cargo and 53.0 to 60.8
for Danger. Four pairs on a shared Mac give little evidence of a clean
build advantage. On unchanged builds Danger took a median of 2.7 ms
longer within pairs.

I timed the commands below on an Apple M1 Pro with Danger 0.1.22,
Cargo 1.100.1 and rustc 1.100.1. The build used the release profile
in gzippy's manifest and dependencies already downloaded on the Mac.

```sh
cargo build --release --locked --offline --bin gzippy
danger build --release --locked --offline --bin gzippy
```

Each clean run started with an empty temporary `CARGO_TARGET_DIR`.
For unchanged builds, I ran `cargo build --release` and
`danger build --release` with the last target directory still warm.
All runs set `CARGO_NET_OFFLINE=true`. I alternated which tool ran first
in each pair, timed each process, then hashed the executable outside
the timed interval. The Mac was shared with other workloads.

The clean-build timer polled for process exit at intervals of up to
50 ms. I discarded the initial unchanged-build timings because the
polling delay was large relative to those runs. The replacement batch
and all gzippy runtime measurements used a blocking wait.

To isolate command startup I temporarily pointed `cargo` in the test
process's `PATH` at `/usr/bin/true`. Over 100 alternating pairs, launching
this stub via Danger took a median of 2.3 ms longer than launching
it directly. This separate control runs no compiler. The table above
uses real Cargo throughout.

## Median wall time in milliseconds

The last two columns compare Danger LLVM with the earlier gzippy branch.
Negative percentages mean less time. Every round ran every binary once.

| Workers | Operation | Before | Port with rustc | Port with Rattle O3 | Port with Danger LLVM | Time change | Wins |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | Level 1 | 2,382.48 | 2,330.16 | 2,341.17 | 2,110.28 | −11.4% | 7/8 |
| 1 | Level 6 | 3,923.42 | 3,945.98 | 4,703.63 | 4,137.69 | +5.5% | 0/8 |
| 1 | Decode | 332.49 | 336.37 | 582.68 | 333.73 | +0.4% | 0/8 |
| 4 | Level 1 | 791.86 | 640.70 | 661.10 | 602.08 | −24.0% | 8/8 |
| 4 | Level 6 | 1,697.61 | 1,583.20 | 2,112.12 | 1,610.71 | −5.1% | 7/8 |
| 4 | Decode | 212.54 | 211.70 | 276.64 | 218.04 | +2.6% | 1/8 |
| 8 | Level 1 | 463.83 | 430.74 | 418.08 | 399.86 | −13.8% | 22/24 |
| 8 | Level 6 | 1,027.21 | 863.62 | 1,153.75 | 897.07 | −12.7% | 23/24 |
| 8 | Decode | 261.40 | 263.40 | 215.62 | 186.00 | −28.8% | 24/24 |

**Where the improvement came from.** At eight workers the new scheduler
alone saved 15.9% at level 6 with rustc. On this updated source,
switching from rustc to LLVM saved 7.2% at level 1 and 29.4% on decode,
but cost 3.9% at level 6. At one worker, LLVM lost all eight level 6
rounds to rustc. At four workers it also lost the decode comparison.

The [eight-worker run](workers-8.csv) includes two more controls.
The previous LLVM build took 399.51, 903.19 and 188.16 ms respectively.
It came from the [earlier 24-round run](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#end-to-end)
before a formatting and lint cleanup. The new LLVM medians were within
1.2% of those controls in the same run. The separate
[main branch](https://github.com/JackDanger/gzippy/commit/afa6e76e92b4)
build took 425.41, 1,025.41 and 265.57 ms respectively. It uses
gzippy 1.1.2, while the port is based on 1.1.1.

## Inside level 6

With one worker, Danger LLVM executed 1.6% more user instructions and
used 8.0% more CPU cycles than the port built with rustc. Both rustc
builds executed 21.92 billion instructions. The scheduler change accounts
for little of the single-worker difference.

| [Four counter runs](level6-one.csv), median | Before | rustc | Rattle O3 | Danger LLVM |
|---|---:|---:|---:|---:|
| Instructions, billions | 21.92 | 21.92 | 21.70 | 22.27 |
| Cycles, billions | 11.84 | 11.87 | 14.23 | 12.83 |
| Branch misses, millions | 109.22 | 109.53 | 109.93 | 108.84 |

One worker uses [the ldx lazy parser](https://github.com/JackDanger/gzippy/blob/6117fc04/src/compress/ldx/compress.dg#L439).
Eight workers use [the parallel encoder’s lazy parser](https://github.com/JackDanger/gzippy/blob/6117fc04/src/compress/deflate/parse/mod.dg#L809).
In the LLVM build these functions accounted for 94.1% and 89.4% of
[sampled cycles](level6-samples.csv) respectively. The samples locate
the hot loops. They do not identify the cost of a particular instruction.

For the counters, rotate the four binaries on CPU 4 and run
`perf stat -e instructions:u,cycles:u,branches:u,branch-misses:u,cache-misses:u -- "$EXE" -n -c -p 1 -6 "$INPUT" >/dev/null`.
For the profiles, use `perf record -e cycles:u -c 1100000` with the same
arguments and the corresponding CPU sets for one and eight workers.
The sample counts use the function ranges in the executable. For the
stripped rustc build, the ranges come from the unwind table, matched
to the symbol-bearing build by prefix and function size.

### Pointer experiment

Could the compiler skip a subtraction when walking a chain of matches?
The [single-worker search](https://github.com/JackDanger/gzippy/blob/6117fc04/src/compress/ldx/hc_matchfinder.dg#L511)
moves a pointer by the difference between two signed links. In a scratch
copy of gzippy, I replaced both uses of
`matchptr.offset(cur_node4 as isize - prev as isize)` with
`in_base_ptr.offset(cur_node4 as isize)` and removed the two unused
`let prev = cur_node4;` bindings. The [proof](../../docs/llvm-backend.md#pointer-updates-in-a-chain-walk)
covers the arithmetic. The unmodified build reproduced the original
Danger LLVM executable byte for byte.

| Level 6, one worker | rustc | Rattle O3 | Danger LLVM | LLVM with direct indexing |
|---|---:|---:|---:|---:|
| [Median time over 8 rounds](pointer-times.csv), ms | 3,967.15 | 4,717.44 | 4,098.12 | 4,084.40 |
| [Instructions over 4 rounds](pointer-counts.csv), median billions | 21.92 | 21.70 | 22.27 | 19.19 |
| Cycles, median billions | 11.80 | 14.20 | 12.34 | 12.28 |

Direct indexing cut the instruction count by 13.8%, but CPU cycles fell
only 0.5%. It won five of eight rounds, with 0.33% lower median time and
a 0.11% median improvement within rounds. Both loops still have to load
the next link before they can follow it. These results give little reason
to change the compiler. The published port keeps the original loop.

To reproduce this test, build the scratch copy with the same LLVM flags
and run the harness below on CPU 4 with `--workers 1 --rounds 8 --cases compress-6`.
Pass the four binaries as `rustc`, `rattle`, `danger-llvm` and `probe`.
The probe's SHA-256 was `b3d979296224fc774bb7f58a3458d52c0ed148860baf003fcdaa70cdaa04676f`.
All four produced the same gzip stream as the earlier one-worker run.

## Other instruction counts

The [informational CI job](https://github.com/JackDanger/gzippy/actions/runs/50914236957)
missed four [instruction-count targets](https://github.com/JackDanger/gzippy/blob/6117fc04/tests/ir_vs_ldx.dg).
I repeated those cases with Cachegrind on both rustc builds. All four
also missed before the scheduler rewrite. The ratios below compare
executed instructions with the same program's ldx implementation at
level 1 and the project's recorded pigz instructions per byte at level 2.

| Fixture | Reference | Target ratio | Before | Port with rustc |
|---|---|---:|---:|---:|
| Text, level 1 | ldx | 1.222 | 1.27278 | 1.27276 |
| Tabular, level 1 | ldx | 1.291 | 1.33258 | 1.33258 |
| Binary, level 2 | pigz | 0.713 | 0.7763 | 0.7763 |
| Noise, level 2 | pigz | 0.781 | 0.8683 | 0.8683 |

## Reproducing the measurements

The [earlier code](https://github.com/JackDanger/gzippy/commit/3f25e0ce7e5d)
already used `.dg` files. Both the earlier code and the
[updated port](https://github.com/JackDanger/gzippy/commit/6117fc04)
used `cargo build --release --locked --bin gzippy` for the rustc
measurements. Default `danger build --release` also uses Cargo and rustc.
The other builds used [gzippy’s port configuration](https://github.com/JackDanger/gzippy/blob/6117fc04/danger/README.md#build-directly-with-danger-on-linux)
with local replacement libraries and `--unproved`. The [scheduler proofs](https://github.com/JackDanger/gzippy/tree/6117fc04/proofs)
are separate from compilation.

The [binary hashes](binaries.sha256) identify the six executables.
The tools were rustc 1.100.1, Danger `cc64c38c` with its in-tree library
and LLVM emitter, Rattle stage 0 `fbafec771` and Clang/LLD 19.1.7.
The LLVM target was x86-64-v3. Each measurement started a fresh process
on a shared Linux machine with warm files and output sent to `/dev/null`.
One and four workers used cores in one L3 cache. Eight used two L3 caches.

The [harness](https://github.com/JackDanger/gzippy/blob/6117fc04/danger/scripts/schedule-bench.py)
read a 211,968,000-byte Silesia tar file and used GNU `gzip -n -6` for
the reference stream. Before timing, it checked that all programs could
decode the reference and that Python gzip could decode their output.
For each worker count, the outputs matched byte for byte across builds.
The partitioning and compressed bytes can change with worker count.
[Five other streams](https://github.com/JackDanger/gzippy/blob/danger/danger/measurements/scheduler/README.md#five-more-gzip-streams)
show the sensitivity to the input.

From the updated gzippy checkout, set `INPUT` to the tar file and `BIN`
to a directory containing the six binaries named in the hash file.

```bash
run_gzippy_comparison() {
  local cpus=$1 workers=$2 rounds=$3
  shift 3
  taskset -c "$cpus" python3 danger/scripts/schedule-bench.py \
    --source "$INPUT" --workers "$workers" --rounds "$rounds" \
    --cases compress-1,compress-6,decompress --csv "workers-$workers.csv" \
    rustc="$BIN/rustc" rattle="$BIN/rattle" before="$BIN/before" "$@" \
    danger-llvm="$BIN/danger-llvm"
}
run_gzippy_comparison 4 1 8
run_gzippy_comparison 4-7 4 8
run_gzippy_comparison 4-11 8 24 previous-llvm="$BIN/previous-llvm" main="$BIN/main"
```

Run `python3 summarize.py` here to verify the recorded
[one](workers-1.csv), [four](workers-4.csv) and [eight](workers-8.csv)
worker samples. The script checks hashes, rounds and run order. It
reports both the ratio of median times used above and the median of
the within-round ratios.
