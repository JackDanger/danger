# Benchmarks: Rattle MPE, Rust and Blood on Apple silicon

Twelve small programs, written in each language with the same algorithm and data, built natively on arm64 macOS
and compared. [Blood](https://github.com/anomalyco/blood) is an early pre-alpha, and says so itself. Rattle MPE's
own `-O3` is new, and its machine code is not proved. These are small programs: they say something about how
the compilers treat loops, checks, allocation and a few library types, and little about large programs.

## In short

<!-- begin:short -->
**As of 2026-12-26**, Rattle MPE at commit `f7703d76b`. Work on two of the large losses (floating point and the
two-thread queue) is under way; the figures here do not include it.

CPU cycles of Rattle MPE `-O3` against Rust's default release build, on an Apple M3 Pro:

- **Far behind:** loops over `f64`. matmul takes 115 times Rust's cycles, nbody 38, spectral 37. The `-O3`
  back end for arm64 declines those functions, and simpler back ends build them.
- **Behind:** the two-thread queue 8.7x, parse 2.2x, sort 2.1x, probe 1.6x.
- **About level:** sieve 1.04x, files 1.00x.
- **Ahead:** sha256 0.83x, hashmap 0.76x (the default maps hash differently), trees 0.46x (the allocators differ).

The geometric mean over the twelve programs is 3.5x Rust; without the three floating-point programs it is much
closer, but they are part of the result. Blood is level with Rust on most programs, far behind it in sorting
(7x), and ahead of both on the hash map as measured, on trees and on the queue.

The [variants](#variants-input-from-a-seed), with input from ten seeds, agree on the floating-point loops and on
sorting. There the lead on the hash map is smaller for Blood: 0.67x against Rattle's 0.68x on the large random case,
which in place of `hashmap` gives geometric means of 3.45x for Rattle and 1.01x for Blood.

In the safety cases below, Rattle's Rust dialect stops or refuses what Rust with overflow checks does. **Plain
Rattle built without `--prove` does not detect an index out of range, an integer overflow or a division by zero:**
it relies on proofs that such a build does not make. With `--prove`, each of those is refused before the program
exists, as are the three raw-pointer faults, which no language here detects when running or compiling.
<!-- end:short -->

![CPU cycles compared with Rust, per program, for Rattle MPE -O3 and Blood](assets/benchmarks.svg)

## Results

Counted on an Apple M3 Pro while it was busy with other work: CPU cycles and instructions retired hold up under
load much better than seconds do. Each figure is the median of five runs. In brackets is the ratio to Rust's
default release build (lower is better).

**CPU cycles, millions**

<!-- begin:cycles -->
| Program | Rust | Rust, overflow checks | Blood | Rattle baseline | Rattle O3 | Rattle O3 whole |
|---|---:|---:|---:|---:|---:|---:|
| sieve | 271 | 244 (0.90x) | 266 (0.98x) | 11,773 (43.42x) | 282 (1.04x) | 271 (1.00x) |
| nbody | 818 | 789 (0.97x) | 854 (1.04x) | 49,972 (61.11x) | 31,146 (38.09x) | 30,450 (37.24x) |
| spectral | 437 | 443 (1.01x) | 406 (0.93x) | 22,416 (51.25x) | 16,283 (37.23x) | 15,917 (36.39x) |
| matmul | 146 | 146 (1.00x) | 149 (1.02x) | 31,324 (214.45x) | 16,779 (114.87x) | 16,674 (114.15x) |
| sort | 398 | 414 (1.04x) | 2,927 (7.35x) | 30,966 (77.79x) | 831 (2.09x) | 828 (2.08x) |
| hashmap | 705 | 686 (0.97x) | 142 (0.20x) | 21,375 (30.34x) | 534 (0.76x) | 569 (0.81x) |
| probe | 476 | 487 (1.02x) | 486 (1.02x) | 13,448 (28.27x) | 768 (1.62x) | 769 (1.62x) |
| parse | 248 | 289 (1.17x) | 259 (1.04x) | 13,323 (53.77x) | 537 (2.17x) | 546 (2.20x) |
| sha256 | 1,547 | 1,577 (1.02x) | 1,378 (0.89x) | 54,857 (35.47x) | 1,291 (0.83x) | 1,295 (0.84x) |
| trees | 4,911 | 4,994 (1.02x) | 1,924 (0.39x) | 50,504 (10.28x) | 2,259 (0.46x) | 2,160 (0.44x) |
| queue | 188 | 160 (0.85x) | 112 (0.60x) | 4,154 (22.06x) | 1,629 (8.65x) | 1,568 (8.33x) |
| files | 1,193 | 1,211 (1.02x) | 1,212 (1.02x) | 66,348 (55.59x) | 1,193 (1.00x) | 1,181 (0.99x) |
| geometric mean of the ratios to Rust | 1.00x | 1.00x | 0.91x | 43.57x | 3.48x | 3.45x |
<!-- end:cycles -->

<!-- begin:total -->
The total with the random hashmap case `hmap-large-50` in place of `hashmap` (lookups in insertion order), and the old total:

| Geometric mean of cycle ratios | Rust | Rust, overflow checks | Blood | Rattle O3 |
|---|---:|---:|---:|---:|
| with the random hashmap case | 1.00x | 1.00x | 1.01x | 3.45x |
| with `hashmap` in insertion order | 1.00x | 1.00x | 0.91x | 3.48x |
<!-- end:total -->

**Instructions retired, millions**

<!-- begin:instructions -->
| Program | Rust | Rust, overflow checks | Blood | Rattle baseline | Rattle O3 | Rattle O3 whole |
|---|---:|---:|---:|---:|---:|---:|
| sieve | 887 | 890 (1.00x) | 887 (1.00x) | 28,565 (32.21x) | 775 (0.87x) | 775 (0.87x) |
| nbody | 2,017 | 2,018 (1.00x) | 2,006 (0.99x) | 105,506 (52.32x) | 79,666 (39.51x) | 79,619 (39.48x) |
| spectral | 1,780 | 2,659 (1.49x) | 2,818 (1.58x) | 51,740 (29.07x) | 49,523 (27.82x) | 49,499 (27.81x) |
| matmul | 557 | 557 (1.00x) | 555 (1.00x) | 115,376 (207.15x) | 80,953 (145.35x) | 80,949 (145.34x) |
| sort | 1,158 | 1,157 (1.00x) | 2,566 (2.22x) | 89,293 (77.08x) | 3,524 (3.04x) | 3,527 (3.04x) |
| hashmap | 916 | 923 (1.01x) | 433 (0.47x) | 38,106 (41.59x) | 842 (0.92x) | 840 (0.92x) |
| probe | 261 | 260 (0.99x) | 259 (0.99x) | 14,123 (54.09x) | 516 (1.98x) | 514 (1.97x) |
| parse | 1,369 | 1,581 (1.15x) | 1,453 (1.06x) | 38,222 (27.92x) | 2,039 (1.49x) | 2,039 (1.49x) |
| sha256 | 4,721 | 4,729 (1.00x) | 4,762 (1.01x) | 193,565 (41.00x) | 6,804 (1.44x) | 6,802 (1.44x) |
| trees | 24,383 | 24,540 (1.01x) | 8,632 (0.35x) | 126,733 (5.20x) | 12,199 (0.50x) | 11,726 (0.48x) |
| queue | 550 | 550 (1.00x) | 112 (0.20x) | 9,851 (17.92x) | 3,129 (5.69x) | 3,073 (5.59x) |
| files | 3,104 | 3,083 (0.99x) | 3,100 (1.00x) | 178,892 (57.63x) | 2,848 (0.92x) | 2,848 (0.92x) |
| geometric mean of the ratios to Rust | 1.00x | 1.05x | 0.84x | 38.56x | 3.57x | 3.55x |
<!-- end:instructions -->

**Peak memory, MiB**

<!-- begin:memory -->
| Program | Rust | Rust, overflow checks | Blood | Rattle baseline | Rattle O3 | Rattle O3 whole |
|---|---:|---:|---:|---:|---:|---:|
| sieve | 4.86 | 4.88 (1.00x) | 4.83 (0.99x) | 4.98 (1.03x) | 4.95 (1.02x) | 4.95 (1.02x) |
| nbody | 1.00 | 1.00 (1.00x) | 0.98 (0.98x) | 1.13 (1.13x) | 1.09 (1.09x) | 1.09 (1.09x) |
| spectral | 1.02 | 1.02 (1.00x) | 0.98 (0.97x) | 1.22 (1.20x) | 1.22 (1.20x) | 1.20 (1.18x) |
| matmul | 10.4 | 10.4 (1.00x) | 10.4 (1.00x) | 10.6 (1.02x) | 10.6 (1.02x) | 10.6 (1.02x) |
| sort | 58.3 | 58.3 (1.00x) | 77.3 (1.33x) | 58.4 (1.00x) | 58.4 (1.00x) | 58.4 (1.00x) |
| hashmap | 137 | 137 (1.00x) | 119 (0.86x) | 135 (0.98x) | 135 (0.98x) | 135 (0.98x) |
| probe | 65.0 | 65.0 (1.00x) | 65.0 (1.00x) | 65.2 (1.00x) | 65.2 (1.00x) | 65.2 (1.00x) |
| parse | 10.1 | 10.1 (1.00x) | 15.3 (1.51x) | 16.5 (1.62x) | 16.4 (1.62x) | 16.5 (1.62x) |
| sha256 | 17.0 | 17.0 (1.00x) | 17.0 (1.00x) | 17.2 (1.01x) | 17.2 (1.01x) | 17.2 (1.01x) |
| trees | 17.1 | 17.1 (1.00x) | 17.6 (1.03x) | 19.2 (1.12x) | 19.2 (1.12x) | 19.2 (1.12x) |
| queue | 1.00 | 1.00 (1.00x) | 1.09 (1.09x) | 1.31 (1.31x) | 1.30 (1.30x) | 1.28 (1.28x) |
| files | 1.05 | 1.03 (0.99x) | 1.02 (0.97x) | 1.27 (1.21x) | 1.23 (1.18x) | 1.25 (1.19x) |
| geometric mean of the ratios to Rust | 1.00x | 1.00x | 1.05x | 1.12x | 1.12x | 1.12x |
<!-- end:memory -->

**Size of the program, KiB, stripped**

<!-- begin:size -->
| Program | Rust | Rust, overflow checks | Blood | Rattle baseline | Rattle O3 | Rattle O3 whole |
|---|---:|---:|---:|---:|---:|---:|
| sieve | 334 | 334 (1.00x) | 148 (0.44x) | 496 (1.49x) | 317 (0.95x) | 317 (0.95x) |
| nbody | 334 | 334 (1.00x) | 132 (0.40x) | 463 (1.39x) | 285 (0.85x) | 285 (0.85x) |
| spectral | 334 | 334 (1.00x) | 148 (0.44x) | 496 (1.49x) | 333 (1.00x) | 349 (1.05x) |
| matmul | 334 | 334 (1.00x) | 148 (0.44x) | 496 (1.49x) | 333 (1.00x) | 333 (1.00x) |
| sort | 334 | 334 (1.00x) | 148 (0.44x) | 496 (1.49x) | 317 (0.95x) | 317 (0.95x) |
| hashmap | 334 | 334 (1.00x) | 148 (0.44x) | 577 (1.73x) | 333 (1.00x) | 333 (1.00x) |
| probe | 334 | 334 (1.00x) | 148 (0.44x) | 496 (1.49x) | 317 (0.95x) | 333 (1.00x) |
| parse | 334 | 334 (1.00x) | 148 (0.44x) | 463 (1.39x) | 333 (1.00x) | 333 (1.00x) |
| sha256 | 334 | 334 (1.00x) | 148 (0.44x) | 512 (1.53x) | 333 (1.00x) | 333 (1.00x) |
| trees | 334 | 334 (1.00x) | 148 (0.44x) | 463 (1.39x) | 317 (0.95x) | 317 (0.95x) |
| queue | 368 | 368 (1.00x) | 392 (1.06x) | 609 (1.65x) | 349 (0.95x) | 349 (0.95x) |
| files | 334 | 334 (1.00x) | 148 (0.44x) | 641 (1.92x) | 398 (1.19x) | 398 (1.19x) |
| geometric mean of the ratios to Rust | 1.00x | 1.00x | 0.47x | 1.53x | 0.98x | 0.99x |
<!-- end:size -->

Which columns check integer overflow: "Rust, overflow checks", Blood and all three Rattle columns (the programs
are in Rattle's Rust dialect, where overflow and bad indices panic). Rust's default release build wraps instead.
All of them check indices. None of the Rattle builds measured here has a proof verdict: they were made without
`--prove`.

### Time in seconds

These are the times of **one machine**, a MacBook Air M1. Each further machine will get its own column (GitHub's
Apple silicon machines are next), and times are never averaged across chips.

<!-- begin:wall -->
| Machine | Chip | macOS | Processors | Load limit | Rounds | Rounds left out |
|---|---|---|---:|---:|---:|---:|
| m1-air | Apple M1 | 26.7.1 | 8 | 5 | 39 | 0 |

Time as a ratio to Rust, taken round by round on the same machine: the geometric mean over the rounds kept, and in brackets the 10th and 90th percentile. With more than one machine, the last column gives each of them the same weight.

| Program | Config | m1-air |
|---|---|---:|
| sieve | Rust, overflow checks | 1.01 (0.98-1.03) |
| sieve | Blood | 1.00 (0.98-1.01) |
| sieve | Rattle O3 | 0.95 (0.92-0.96) |
| sieve | Rattle O3 whole | 0.97 (0.92-0.98) |
| nbody | Rust, overflow checks | 1.00 (0.97-1.00) |
| nbody | Blood | 0.99 (0.96-1.00) |
| nbody | Rattle O3 | 30.49 (29.24-31.38) |
| nbody | Rattle O3 whole | 30.38 (29.06-31.47) |
| spectral | Rust, overflow checks | 1.00 (0.99-1.01) |
| spectral | Blood | 1.02 (1.00-1.02) |
| spectral | Rattle O3 | 23.50 (22.75-24.23) |
| spectral | Rattle O3 whole | 23.60 (22.75-24.61) |
| matmul | Rust, overflow checks | 1.00 (0.96-1.04) |
| matmul | Blood | 1.00 (0.95-1.00) |
| matmul | Rattle O3 | 81.63 (73.84-89.04) |
| matmul | Rattle O3 whole | 82.49 (73.97-90.92) |
| sort | Rust, overflow checks | 0.99 (0.98-1.01) |
| sort | Blood | 6.00 (5.62-6.33) |
| sort | Rattle O3 | 1.89 (1.84-1.93) |
| sort | Rattle O3 whole | 1.89 (1.84-1.93) |
| hashmap | Rust, overflow checks | 1.01 (0.99-1.03) |
| hashmap | Blood | 0.34 (0.31-0.36) |
| hashmap | Rattle O3 | 0.74 (0.72-0.76) |
| hashmap | Rattle O3 whole | 0.74 (0.73-0.75) |
| probe | Rust, overflow checks | 1.00 (0.98-1.01) |
| probe | Blood | 0.99 (0.98-1.00) |
| probe | Rattle O3 | 1.37 (1.31-1.40) |
| probe | Rattle O3 whole | 1.36 (1.27-1.38) |
| parse | Rust, overflow checks | 1.25 (1.19-1.28) |
| parse | Blood | 1.12 (1.09-1.13) |
| parse | Rattle O3 | 2.31 (2.18-2.41) |
| parse | Rattle O3 whole | 2.31 (2.21-2.42) |
| sha256 | Rust, overflow checks | 1.00 (0.99-1.01) |
| sha256 | Blood | 0.94 (0.94-0.94) |
| sha256 | Rattle O3 | 0.81 (0.80-0.81) |
| sha256 | Rattle O3 whole | 0.81 (0.80-0.83) |
| trees | Rust, overflow checks | 1.02 (1.01-1.02) |
| trees | Blood | 0.50 (0.50-0.51) |
| trees | Rattle O3 | 0.47 (0.45-0.48) |
| trees | Rattle O3 whole | 0.46 (0.44-0.47) |
| queue | Rust, overflow checks | 1.06 (0.80-1.36) |
| queue | Blood | 0.44 (0.21-0.55) |
| queue | Rattle O3 | 4.28 (2.49-4.77) |
| queue | Rattle O3 whole | 4.23 (2.48-4.83) |
| files | Rust, overflow checks | 0.99 (0.68-1.14) |
| files | Blood | 0.93 (0.72-1.10) |
| files | Rattle O3 | 0.98 (0.63-1.20) |
| files | Rattle O3 whole | 1.07 (0.66-1.48) |

Over the programs timed on m1-air, the geometric mean: Rust, overflow checks 1.03x, Blood 0.93x, Rattle O3 2.93x, Rattle O3 whole 2.95x of Rust's time.

Median seconds of Rust's build on each machine, for scale (not to be averaged across chips):

| Program | m1-air (Apple M1) |
|---|---:|
| sieve | 0.079 |
| nbody | 0.215 |
| spectral | 0.163 |
| matmul | 0.054 |
| sort | 0.133 |
| hashmap | 0.167 |
| probe | 0.164 |
| parse | 0.076 |
| sha256 | 0.501 |
| trees | 1.279 |
| queue | 0.051 |
| files | 0.613 |
<!-- end:wall -->

## Variants: input from a seed

The programs above use fixed patterns, and a fixed pattern can favour a language. These cases make their input
from a seed read at run time. What each one tests, and whom we expected it to favour, was written in
[`bench-native/README.md`](../bench-native/README.md#variants) before they were measured.

<!-- begin:variants -->
Counted on an Apple M3 Pro, 10 seeds. Rust's column is the median of its cycles without the generator, in millions; the others are the median ratio to Rust with the same seed, and in brackets the smallest and the largest.

| Case | Rust | Rust, overflow checks | Blood | Rattle O3 |
|---|---:|---:|---:|---:|
| hmap-small-10 | 189 | 0.93 (0.72-1.16) | 0.56 (0.42-0.74) | 0.60 (0.41-0.99) |
| hmap-small-50 | 211 | 1.02 (0.94-1.23) | 0.60 (0.55-0.74) | 0.67 (0.46-0.89) |
| hmap-small-90 | 185 | 1.03 (0.86-1.20) | 0.46 (0.36-0.61) | 0.60 (0.23-0.80) |
| hmap-large-10 | 1,476 | 0.97 (0.87-1.11) | 0.77 (0.70-0.87) | 0.71 (0.65-0.83) |
| hmap-large-50 | 1,825 | 0.98 (0.89-1.07) | 0.67 (0.60-0.79) | 0.68 (0.62-0.79) |
| hmap-large-90 | 1,926 | 1.03 (0.88-1.16) | 0.68 (0.56-0.74) | 0.66 (0.60-0.77) |
| gather | 615 | 0.97 (0.83-1.13) | 1.01 (0.90-1.22) | 1.04 (0.91-1.19) |
| chase | 2,859 | 1.00 (0.97-1.05) | 1.01 (0.95-1.05) | 0.99 (0.97-1.04) |
| hist-small | 165 | 0.97 (0.36-10.97) | 0.76 (0.40-10.22) | 1.17 (0.43-11.58) |
| hist-large | 692 | 1.10 (0.87-1.21) | 1.43 (1.22-1.62) | 2.17 (1.71-2.42) |
| sort-random | 413 | 1.03 (0.96-1.12) | 7.48 (6.98-8.18) | 2.08 (1.80-2.37) |
| sort-sorted | 59.3 | 1.01 (0.68-1.64) | 1.38 (0.80-1.82) | 1.24 (0.46-2.56) |
| sort-few | 137 | 1.05 (0.74-1.20) | 18.02 (16.19-25.46) | 2.22 (1.48-3.05) |
| sort-struct | 130 | 0.85 (0.75-1.13) | 1.61 (1.23-1.75) | 1.18 (0.89-1.50) |
| sort-small | 59.1 | 1.08 (0.70-1.26) | 1.99 (1.60-2.55) | 2.11 (1.31-2.96) |
| nbody7 | 263 | 1.06 (0.90-1.59) | 1.20 (0.82-1.32) | 53.81 (44.47-64.34) |
| matmul-small | 97.9 | 1.04 (0.69-1.35) | 0.98 (0.67-1.38) | 92.18 (78.27-120.41) |
| matmul-large | 155 | 1.03 (0.81-1.24) | 1.15 (0.91-1.65) | 108.70 (88.53-133.05) |
<!-- end:variants -->

The Rattle column is as of the same compiler as the rest of the page (`f7703d76b`). What came out, against what
was expected:

- **Hash map:** with random use Rattle and Blood take fewer cycles than Rust (0.46-0.77x as medians). Blood's lead
  is much smaller than in the insertion-order program (0.20x), as expected.
- **gather and chase:** level, as expected; memory decides.
- **hist:** not as expected for Blood, which is behind Rust on the large table (1.4x). Rattle takes 2.2x there.
- **sort:** Blood is far behind on random input (7.5x) and more on few distinct values (18x). Rattle takes about
  2x on random, few and small inputs, and about 1.2x on sorted input and structs.
- **nbody7 and matmul:** Rattle is as far behind as on the fixed programs. With 7 bodies read at run time its
  ratio is 54x (38x in `nbody`), while Blood's goes from 1.04x to 1.20x.
- **Noise:** where the generator is a large part of the run (`hist-small`, `sort-sorted`), the difference of two
  cycle counts is unsteady, which the wide brackets show. Instructions are steady there: on `hist-small`, Blood
  runs about 1.5 times and Rattle about 2.2 times Rust's.

## Safety

The same small faults in each language. Every cell was run; the programs are in
[`bench-native/safety/`](../bench-native/safety/).

The last column is `rattle-prove --prove-only` on a small function for the fault and on its correct form
(`safety/proof/*_ok.rt`): each faulty one is refused and each correct one accepted, with one line that lets the
default tactic try every goal (`proofs/Lib.antt`). The three faults that the compiler already refuses need no proof.

<!-- begin:safety -->
| Fault | Rust release | Rust, overflow checks | Blood | Rattle, Rust dialect, not proved | Plain Rattle, not proved | Plain Rattle, `--prove` |
|---|---|---|---|---|---|---|
| Index out of range | stopped at run time | stopped at run time | stopped at run time | stopped at run time | **undetected** | refused by the proof |
| Integer overflow | **undetected** | stopped at run time | stopped at run time | stopped at run time | **undetected** | refused by the proof |
| Division by zero | stopped at run time | stopped at run time | stopped at run time | stopped at run time | **undetected** | refused by the proof |
| Unwrap of nothing | stopped at run time | stopped at run time | stopped at run time | stopped at run time | stopped at run time | refused by the proof |
| Reference kept while the vector grows | refused when compiling | refused when compiling | refused when compiling | refused when compiling | refused when compiling | refused when compiling |
| Data race | refused when compiling | refused when compiling | refused when compiling | refused when compiling | refused when compiling | refused when compiling |
| Read of a variable never set | refused when compiling | refused when compiling | refused when compiling | refused when compiling | refused when compiling | refused when compiling |
| Use after free, raw pointer | **undetected** | **undetected** | **undetected** | **undetected** | **undetected** | refused by the proof |
| Data race, raw pointer | **undetected** | **undetected** | **undetected** | **undetected** | **undetected** | refused by the proof |
| Read of uninitialised memory, raw pointer | **undetected** | **undetected** | **undetected** | **undetected** | **undetected** | refused by the proof |
<!-- end:safety -->

## Method

<!-- begin:versions -->
- **Machine for the counts:** Apple M3 Pro, macOS 26.7.2.
- **Rust:** rustc 1.97.1 (Homebrew), `-C opt-level=3 -C target-cpu=apple-m1 -C panic=unwind`, edition 2021, no
  LTO; "overflow checks" adds `-C overflow-checks=on`.
- **Blood:** release v0.0.23, `blood-0.0.23-macos-arm64.tar.gz`, SHA-256
  `f211878a859e2c230a952092a10b07979783afc18d68ab321f4ea927c3e34355`; `blood build --release --opt 3 --lto thin`.
  Its documentation names these settings to try for speed; no PGO was used in any language. It has no build
  without overflow and bounds checks, so there is one Blood column.
- **Rattle MPE:** the compiler built from commit `f7703d76b` (SHA-256
  `81cd0c456e0468dccbca4616b06430cfe09d03e8314f783d0ab9d2931fe07f72`), with the library of main. Built with
  `tools/rattle-mac/build.sh`: baseline with no option, O3 with `--native-o3`, O3 whole with
  `--native-o3 --whole-program`. This compiler can't build with Quick alone, so there is no Quick column. An
  O3 build leaves the functions that its optimizing backend declines to Quick or to the baseline generator.
- **What is proved of these builds:** nothing was. They were built without `--prove`. With `--prove`, this
  compiler builds the baseline only; a verdict is then about the MIR, not about the Mach-O writer or the
  runtime's C half. Its O3 is not proved to write what the MIR says.
<!-- end:versions -->

- **Programs.** [`bench-native/programs/`](../bench-native/programs/). Each `.rs` file is compiled both by
  `rustc` and by Rattle, byte for byte the same file. The Blood versions are in `programs/blood/`. Every
  program prints a checksum, and nothing is measured unless all builds print the same.
- **Counts.** `proc_pid_rusage` of each finished process: instructions retired, cycles (performance and
  efficiency cores together) and peak physical footprint. They include starting the process. Runs of the
  configurations are interleaved.
- **Isolation.** Blood's compiler and everything that was measured ran under `sandbox-exec` with no network
  and writes only in the benchmark's output folder.
- **Time.** Each round runs every program once in every configuration, in the order A B C D in one round and
  D C B A in the next. A round is left out if the 1-minute load before or after it is above half the number of
  processors plus one, a rule fixed before any data was taken. Ratios are taken within one round on one machine,
  and seconds are never averaged across chips. The Rattle baseline build is counted but not timed.
- **Run it yourself.** See [`bench-native/README.md`](../bench-native/README.md).

### Where the programs differ

<!-- begin:differences -->
The algorithm and the data are the same. These are the places where the languages, or their libraries, differ:

- **hashmap** (lookups in insertion order, the best case for a dense map) measures the default map of each library, not only the compiler. Rust hashes with SipHash-1-3
  and a random seed, which resists chosen keys. Rattle's default is a fixed FoldHash, and Blood's a fixed fast
  hash that also keeps insertion order. **probe** is the same job with a table and hash written in the program.
- **sort** calls each library's stable sort: three different implementations.
- **trees** and everything that allocates use each language's allocator: macOS's `malloc` for Rust, their own
  runtimes for Rattle and Blood.
- **queue:** Rattle's library has no channel, so Rust and Rattle use a `Mutex`, two `Condvar`s and a
  `VecDeque` with a limit of 1024. Blood uses its bounded `Channel` of 1024, which is the usual way there and
  may wake threads differently. Instruction counts of this program also depend on how the two threads meet.
- **files:** Blood reads with `std.os.read` (which needs its `ffi` grant) and closes with `defer`. Rust and
  Rattle use `std::fs::File`. None of them asks for a sync to the disk.
- **sha256:** Blood has no `!` on integers in this release, so `!e & g` is written `(e ^ 0xffffffff) & g`.
- Blood has no `as`: conversions are methods. Its integer conversions truncate like Rust's `as`.
<!-- end:differences -->

## Known weaknesses

<!-- begin:weaknesses -->
- **Small programs, few of them.** Twelve kernels say little about large programs. They were written by people
  who work on Rattle MPE, who also chose them.
- **A fixed pattern favours someone.** The hashmap program looks keys up in the order they were inserted. That is
  the best case for a map that keeps its entries in that order, which Blood's does: with the lookups shuffled
  (measured once, not part of the tables) Blood's cycles more than doubled, Rust's and Rattle's rose by about a
  sixth. The variants above, with input from a seed, show how much.
- **One chip for the counts, one machine for the times.** The counts are from a busy Apple M3 Pro. The times are
  from one Apple M1 that was not idle (load 2.2 to 3.4; trees in a later run of its own, load 2.6 to 2.9). Times from GitHub's Apple silicon
  machines are to come.
- **Libraries and runtimes are measured with the compilers:** hashmap, sort, trees, queue and files depend much
  on them.
- **The proof column is about single small functions**, not whole programs.
- **No proofs in the measured builds**, and no Quick column.
- **Young software.** Blood is a pre-alpha and Rattle MPE's `-O3` is new; either may change these figures soon.
- **Tuning for benchmarks:** `compiler/` and `std/` of Blood v0.0.23 were searched for code that recognises
  benchmark programs, and none was found. Comments show inlining limits chosen with an nbody function in mind
  (`compiler/bir/operands.blood` lines 765 and 786, `compiler/llvm/body/function.blood` line 75).
<!-- end:weaknesses -->
