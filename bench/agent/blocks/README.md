# Eight workers claiming blocks at runtime

Each worker claims the next block with a sequentially consistent fetch-add,
hashes it and contributes its subtotal to one shared atomic. All 1,024
blocks run 500,000 dependent multiply/XOR steps each. The assignment is
unknown at compile time. The same eight-worker binaries ran on one and eight
physical cores of a shared AMD EPYC 7282 at idle scheduling priority.

| Compiler path | One core, ms | Eight cores, ms | Speedup | Active CPUs |
|---|---:|---:|---:|---:|
| Danger → rustc | 648.18 | 84.94 | 7.63× | 7.76 |
| Danger → Rattle O3 | 647.10 | 82.96 | 7.80× | 7.87 |
| Rattle O3 | 646.96 | 82.88 | 7.81× | 7.87 |
| rustc -O | 648.11 | 84.47 | 7.67× | 7.78 |

Each cell is a median. Speedup divides the two elapsed medians. Active CPUs
is the median of child user plus system CPU time divided by elapsed time
in each eight-core run, including launch. The default Danger path trailed
Rattle by 2.49% and rustc by 0.55%. The Rattle-backed Danger build trailed
standalone Rattle by 0.10%. This small difference changed sign across runs.
Both Danger paths failed the strict median check.

The [model](blocks.dg) checks the sum with two workers and three short
blocks. Adding each digest twice violates the invariant. Native validation
checks eight worker reports, 1,024 total claims, the sum of partial results
and the largest observed aggregate against the sequential reference
522,814,382,048. The reference sums the final residues modulo 1,000,000,007
for initial states 1 through 1,024, using unsigned 64-bit wrapping multiply.
This aggregate check cannot rule out every possible hash collision.

## Reproduction

Use the [comparison setup](../../README.md) with `--tasks blocks` at each
step. Add `--with-danger-o3` at build and measurement. The four binaries
used the Linux toolchains listed there. Run these commands from the staged
directory, adjusting CPU affinity to pick distinct physical cores.

```sh
python3 compare.py build . --tasks blocks --with-danger-o3
taskset -c 0,1,2,5,7,9,10,11 chrt --idle 0 python3 compare.py measure . --tasks blocks --with-danger-o3 --seed 91 --rounds 101 --csv all.csv --cpu-csv all-cpus.csv
taskset -c 1 chrt --idle 0 python3 compare.py measure . --tasks blocks --with-danger-o3 --seed 91 --rounds 9 --warmups 1 --csv single.csv --cpu-csv single-cpus.csv
```

The strict check exits nonzero on a loss after saving both files. The
eight-core run used three warmups. See [elapsed times](all.csv) and
[CPU ratios](all-cpus.csv), plus [one-core times](single.csv) and
[CPU ratios](single-cpus.csv). Earlier runs include [41 three-way rounds](times.csv)
with [CPU ratios](cores.csv) and [31 four-way rounds](backends.csv) with
[CPU ratios](backend-cpus.csv).
