# Building the full gzippy port

In the [`danger` checkout](https://github.com/JackDanger/gzippy/tree/6117fc04),
`danger build --release` and `cargo build --release` produced identical
executables on both computers. With eight AMD workers the port saved
14.7% at level 6 compared with [main](https://github.com/JackDanger/gzippy/tree/afa6e76e).
Both builds got that improvement. Selecting the LLVM backend saved another
29.1% on the reference decode and cost 2.4% at level 6, relative to
Cargo on the port.

## Which compiler ran?

The [manifest](https://github.com/JackDanger/gzippy/blob/6117fc04/Cargo.toml#L58-L86)
gives rustc two `.dg` entry points. A trace of separate builds in the Mac
checkout showed the same arguments to Cargo and to rustc for each target.
The Cargo feature set selects Rust-compatible modules. For example,
[`infra/mod.dg`](https://github.com/JackDanger/gzippy/blob/6117fc04/src/infra/mod.dg)
chooses `ring.dg` directly. With the port enabled it chooses
[`reorder_window.dg`](https://github.com/JackDanger/gzippy/blob/6117fc04/src/infra/reorder_window.dg),
which calls the same helpers and supplies the scheduling model.

| Invocation, all with `--release` | Compiler | Dependencies |
|---|---|---|
| `cargo build` or `danger build` | rustc | Cargo defaults |
| `danger build --backend rattle-o3` | Rattle O3 | Port configuration |
| `danger build --backend llvm` | Rattle MIR, LLVM and lld | Port configuration |

The last two builds select `cfg(feature = "danger")`, ten local libraries
and four omitted dependencies. Their times include any effect of those
choices. These are unproved builds. The [57 checked declarations](https://github.com/JackDanger/gzippy/tree/6117fc04/proofs)
cover scheduling properties. The local explorer matched all 39 expected
outcomes across five bounded models, including deliberate faults.
The [demo](../../bench/agent/counter/counter.dg) explores a different
program and has no bearing on the speed of a gzip executable.

## Linux on an AMD EPYC 7282

Each cell gives median elapsed milliseconds for a fresh process. Lower is
faster. A row links to the raw samples. `stock` in the CSV represents both
Cargo and default Danger on the port. All four builds produced matching
bytes for each input and thread count.

| Workers | Workload | Main, rustc | Port, rustc | Port, Rattle O3 | Port, LLVM |
|---:|---|---:|---:|---:|---:|
| [8](linux-8.csv) | Level 1 | 419.77 | 393.60 | 395.61 | **385.63** |
| 8 | Level 6 | 1,027.17 | **876.05** | 1,152.56 | 897.30 |
| 8 | Decode | 274.14 | 256.22 | 202.11 | **181.76** |
| [4](linux-4.csv) | Level 1 | 735.62 | 568.18 | 574.53 | **559.36** |
| 4 | Level 6 | 1,700.29 | **1,569.75** | 2,105.75 | 1,610.96 |
| 4 | Decode | 232.03 | **222.26** | 284.78 | 222.50 |
| [1](linux-1.csv) | Level 1 | 2,232.90 | 2,277.64 | 2,266.01 | **2,049.66** |
| 1 | Level 6 | **3,923.95** | 3,932.36 | 4,675.89 | 4,092.17 |
| 1 | Decode | 342.09 | 340.17 | 590.96 | **334.26** |

The [harness](https://github.com/JackDanger/gzippy/blob/6117fc04/danger/scripts/schedule-bench.py)
checks each executable against the original input before timing, shuffles
the order each round and sends timed output to `/dev/null`. The 8, 4 and
1 worker runs used 25, 15 and 13 rounds on physical cores 6–13, 6–9 and 0,
respectively. The host was shared. Other tests used separate CPU sets.
Small differences can change sign across repeats.

### Other gzip streams

The reference was produced with `gzip -n -6`. A different encoding of the
same Silesia file reversed the decode result. These are [19 rounds with
eight workers](linux-streams8.csv). Also see [13 rounds with one worker](linux-streams1.csv).

| Input | Main, rustc | Port, rustc | Port, Rattle O3 | Port, LLVM |
|---|---:|---:|---:|---:|
| Second Silesia encoding | 185.20 | **165.79** | 201.80 | 168.29 |
| NASA HTTP logs | 204.22 | 203.45 | 452.27 | **198.34** |
| Mixed files | 297.37 | 270.39 | 329.53 | **261.43** |
| Weights | 88.17 | 73.39 | 121.87 | **68.69** |
| Parquet | 621.60 | **600.54** | 668.35 | 605.64 |

## Apple M1 Pro

The [file-output harness](../gzippy.py) includes stdout writes and
checks the digest of every timed result. It times identical executables
once. Compare columns within a row. The Linux harness uses a different
output destination.

| Workers | Rounds | Level 1, Cargo / Danger | Rattle O3 | Level 6, Cargo / Danger | Rattle O3 | Decode, Cargo / Danger | Rattle O3 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| [8](mac-8.csv) | 13 | 262.33 | 1,126.48 | 554.23 | 1,737.93 | 223.58 | 482.19 |
| [4](mac-4.csv) | 7 | 373.06 | 1,244.25 | 999.80 | 2,845.49 | 227.76 | 540.78 |
| [1](mac-1.csv) | 7 | 1,409.33 | 3,377.15 | 2,424.21 | 9,481.44 | 402.42 | 1,212.73 |

The 0.1.24 ARM64 toolchain trapped on a prefetch in the 9 MB compression
test after passing the empty and one-byte inputs. The table uses a compiler
rebuilt from [the integrated sources](../../rattle/rattle) with the
0.1.24 standard library. It passed the round trips with both files and
pipes. The [packaging check](../../scripts/package-rattle-toolchain.sh)
now runs a prefetch and clones a file handle on Apple silicon.
The LLVM backend targets Linux, so it has no Mac timing here.

## Reproduce

Use rustc 1.100.1, the Danger CLI with [port selection](../../docs/gzippy-port.md)
and, on Linux, the 0.1.24 Rattle toolchain with Clang and lld 19.1.1.
Use the same checkout and target path for both rustc builds. In a scratch
checkout of `6117fc04` with submodules initialized, run the following.

```sh
out=$(mktemp -d)
export CARGO_TARGET_DIR="$out/target"
cargo build --release --locked --bin gzippy
cp "$CARGO_TARGET_DIR/release/gzippy" "$out/cargo"
cargo clean --target-dir "$CARGO_TARGET_DIR"
danger build --release --locked --bin gzippy
cp "$CARGO_TARGET_DIR/release/gzippy" "$out/stock"
cmp "$out/cargo" "$out/stock"
danger build --release --locked --backend rattle-o3 -o "$out/rattle"
danger build --release --locked --backend llvm -o "$out/llvm"
for name in stock rattle llvm
do
    python3 danger/scripts/roundtrip.py "$out/$name"
done
taskset -c 6-13 python3 danger/scripts/schedule-bench.py \
    --source "$SILESIA" --workers 8 --rounds 25 \
    --cases compress-1,compress-6,decompress --csv "$out/results.csv" \
    main="$MAIN_BINARY" stock="$out/stock" rattle="$out/rattle" llvm="$out/llvm"
```

`MAIN_BINARY` is the Cargo release executable from `afa6e76e`. On a Mac,
omit the LLVM build and use the following from this Danger checkout.

```sh
python3 bench/gzippy.py --source "$SILESIA" --workers 8 --rounds 13 \
    --binary cargo="$out/cargo" --binary danger="$out/stock" \
    --binary rattle="$out/rattle" --csv "$out/mac.csv"
```

Run `python3 summarize.py` in this directory to validate all sample
counts, positions and output hashes and recalculate the medians.
The [checksums](sha256.txt) identify the original 211,968,000-byte
tar archive, gzip inputs and measured binaries.
