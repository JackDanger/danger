# Rust reach: running existing Rust with Danger

How much existing Rust compiles and runs with Danger, how that is measured, and the ordered plan to
raise it. Each item says what it unlocks in the corpus, what it does for the
[gzippy port](gzippy-port.md), how it would be built, and what it costs.

## How reach is measured

| Script | What it checks | Where the result is |
|---|---|---|
| `scripts/corpus.sh run` | Each crate of `corpus/crates.lock` compiled as a library, unproved, on the fork's dev compiler: the top 200 crates on crates.io by recent downloads, with their dependencies resolved for x86-64 Linux | [corpus/report.md](../corpus/report.md) |
| `scripts/programs.sh` | Each single-file program: `bench/*.rs`, the fork's `tools/mir-llvm/tests/programs/*.rs` and its single-file tests, built with `rustc -O`, Rattle O3 and LLVM, and compared by output and exit status | [corpus/programs.md](../corpus/programs.md) |
| `scripts/unchanged.sh` | Programs built by two compilers, before and after a change | Its exit status: the Rattle O3 executable, the MIR and the LLVM IR must be byte for byte the same |

What the corpus number does and doesn't say:
- **It is fast and runs nothing.** A run takes about 20 seconds for 238 crates. No build script,
  procedural macro, test or Cargo runs, so every step below reruns it.
- **It counts libraries that compile, not programs that run.** A crate that compiles type-checks
  and lowers, unproved. Nothing yet runs its tests, and no verdict covers it. Of the crates that
  compile, 7 `windows_*` crates, `windows-targets` and `cfg_aliases` are empty on Linux.
- **Its headline counts procedural macro crates.** Those 15 never compile with Danger by design.
  The report's second headline leaves them out.
- **Build scripts never run,** so a `cfg` that a crate's build script would print is off. 30 of
  the top 200 have one.
- **Its unlock counts are upper bounds.** A crate's *first cause* is the first error its compile
  gives, and fixing that can reveal another cause behind it. "Alone" counts the crates left with no
  *known* blocker. The "expected" column below assumes that each step yields half of its
  upper-bound gain. That ratio is a guess until the first two steps measure it.
- **The lock is frozen for this plan.** Re-locking changes both the denominator and the versions,
  so it is a step of its own, reported as its own delta.

## What blocks the corpus

At the fork's `fork/danger` of 2026-12-20, **32 of 200 crates compile (16.0%)**; leaving out the 15
procedural macro crates, 32 of 185 (17.3%). Of the single-file programs, 99 of 126 (78.6%) build
and run identically on rustc, Rattle O3 and LLVM.

Most failures sit behind a few hub crates. The figures count the top-200 crates whose dependencies
include each one:
- `proc-macro2` (45) and `syn` (43): procedural macros;
- `libc` (20): C variadic declarations;
- `bytes` (13): unsized types;
- `log` (11): `Location::caller()` returns a value here, and a `&'static Location` in Rust;
- `allocator-api2` (8), and through it `hashbrown`: `GlobalAlloc`;
- `serde_core` (7): it declares its modules inside a macro.

## The small tier

The Rust dialect now accepts these four, and `std` gains one call. A `.rt` file still refuses each
of the four.

| Feature | Semantics in the dialect | Back ends | Proofs |
|---|---|---|---|
| `static mut` | A static in writable memory whose place is behind a `*mut`. Naming it needs `unsafe`, except under `&raw`, and it need not be `Sync`. | Both, with no new lowering: it is the static's address, as for any static | Code that touches one is proved by hand, as raw-pointer code is |
| `include_bytes!` | A `&'static [u8; N]` of the file's bytes, read with the source, from a literal path | Both: it is a byte string | Unchanged |
| `#![crate_name]`, `#![crate_type]` | Erased: the build names the crate and its kind | Both | Unchanged |
| `extern "C" { .. }` before edition 2024 | `unsafe extern "C"`, as Rust had it | Both | Its declarations are assumed, as with `unsafe extern` |
| `os::linux::sched_setaffinity` | A generated system call whose test allows only the calling thread and a mask that is not null | Both | Its contract is generated with the rest of the table |

**None of them moved the headline.** The crates that use them stop first at a larger cause:
- `libc` stops at C variadics.
- `log` stops at `Location`.
- The rest stop at unsized types.

They were still needed. `libc` and `libdeflate-sys`, gzippy's first two blockers, are past them,
and 12 programs that use none of them build byte for byte the same.

The rest of the small tier is in the order below: `core::arch`, `#[target_feature]`, `asm!`,
`include!`, and `repr(C)` on an enum.

### `asm!`, `repr(C)` on enums, `union` and `repr(packed)`

Branch `wip/dialect` of the fork has the first two, and MIR's layout for the rest. None of it is built or run yet.
Its differential programs wait for the integration build: `inline_asm.rs`, `global_asm.rs` and
`c_enums.rs` under `tools/mir-llvm/tests/programs`.

| Feature | Meaning | Back ends | What a verdict covers |
|---|---|---|---|
| `repr(C)`, `repr(C, uN)` on an enum without fields | A 32-bit tag, or the written one, through MIR's existing tag layout | Both | Unchanged. It needs no new proof |
| `repr(C)` on an enum with fields | MIR's `c_payloads` form: a tag, and then every variant at one offset, as C's union of them | mir-llvm. Rattle's back ends wait for their layout code and its proofs | Unchanged once those proofs exist |
| `asm!`, `global_asm!` | LLVM inline or module assembly with rustc's x86-64 constraints and options. A `const` must be an integer literal, and `sym` is refused | LLVM. On Rattle's back ends, reaching an `asm!` aborts, so a path that checks for the feature first still runs | Nothing after an `asm!`: MIR sees an abort there. The assembly is trusted, as LLVM is |
| `union` | MIR's `overlaid` form: each field a variant at offset 0, no tag or niche, and any bytes are a value. A field read reinterprets bytes, in `unsafe` | mir-llvm's layout. The front end's `union` item and Rattle's back ends are still to write | A field read is proved by hand |
| `repr(packed)`, `packed(n)` | MIR's `pack`: field alignment capped before placement. A reference to an unaligned field is to be refused, and a field read or write to go through MIR's `Unaligned` projection | Resolve and mir-llvm's layout. The unaligned places and Rattle's back ends are still to write | Unchanged for code that doesn't name a packed field |

`asm!` is written down to the type system. The expander turns each call into a call of
`core::inline_asm::block`, whose type argument spells out the template, options and operands.
mir-llvm replaces that call, so MIR, the borrow checker and the proofs are unchanged. MIR's
`Repr` now has `pack` and `form`, defined in `Layout/Rules.antt`. The proofs about
`arrangement_of`, the back ends' layout code and the front end's `union` are the remaining work.

## Order and estimate

The steps that both the corpus and gzippy need come first. Then come gzippy's own steps, the
cheap corpus steps, and the large ones. Step 2 runs before step 1. Without `is_x86_feature_detected!`
and `#[target_feature]`, crc32fast's `pclmulqdq` path compiles out, and its table runs 667M
instructions where rustc's build runs 96M. That makes gzippy's decode 1.2× slower than rustc's.

Columns:
- **Corpus, upper bound:** the share of the 200 that would compile once this step and every one
  above it are done, by the report's blocker logic.
- **Corpus, expected:** the same, adding half of each step's gain.
- **Days:** agent-days. An agent-day is one agent with the fast loop, the differential tests and
  one bootstrap.

| Step | What | gzippy | Corpus (blocks / alone) | Days | Cumulative | Corpus, upper bound | Corpus, expected |
|---|---|---|---|---|---|---|---|
| 0 | Measurement: a run fails when a crate that compiled regresses. Dev-dependencies go into the lock. A second metric builds each crate's tests that compile and runs them on both back ends against rustc. | | | 5 | 5 | 16.0% | 16% |
| 1 | `std` system calls and allocation: `writev`, `vmsplice`, `fcntl`, `lseek`, `sysconf`, `process::Command`, `env::set_var`, `read_volatile`, and `GlobalAlloc` with a thin-pointer allocator API. Also the rest of the corpus's std gap. Each is a library addition in `os::linux` and `std`, proved safe like the rest of `std`. | Replaces libc's wrappers and rpmalloc | 27 / 14 | 12 | 17 | 23.0% | 20% |
| 1a | A file mapping: a MIR operation `map_file` beside `map_pages`, whose pages read as the file's bytes, with refinement proofs on both back ends. Then `mmap`, `munmap` and `madvise` as `unsafe` calls, and a read-only private mapping type. MIR knows only anonymous pages today, so a read through a mapped file has no meaning a proof could use. | Maps its input, which it copies today | none | 8 | 25 | 23.0% | 20% |
| 1b | Dying by a received signal: a MIR ending "killed by signal N", beside `exit_group`, with refinement proofs in the back end's `Signals` proofs. Then `Signals` can end the process by the signal it received, after cleanup. The back end's theorem doesn't count an executable that signals itself as killed, so a system call alone would make that theorem false. No `sigaction` handler is added: a handler runs at any point and can't be verified. | Removes its partial output on SIGINT and dies by the signal; today it exits with 128 plus the number | none | 4 | 29 | 23.0% | 20% |
| 2 | `core::arch`, `#[target_feature]` and `is_x86_feature_detected!`. The intrinsics gzippy and the corpus name are calls that only LLVM lowers, to `llvm.x86.*`. On Rattle's back ends, detection answers false, so code that checks at run time takes its portable path there. Only code that skips the check is refused. | Its 6 `#[target_feature]` functions and 10 checks | 8 / 3 and 7 / 4 | 6 | 35 | 26.5% | 21% |
| 3 | `asm!` as LLVM inline assembly. On Rattle's back ends it is refused, unless detection already keeps it from running. | The BMI2 Huffman loop | 7 / 1 | 3 | 38 | 27.0% | 22% |
| 4 | Unsized types. Rattle has none: `&str`, `&[T]` and `Box<dyn A>` are two-word structs. Gzippy's subset (`NonNull<[u8]>`, `slice_from_raw_parts`, `*const dyn Any`) comes first, as a two-word raw pointer. Then come the corpus's cases: impls for `str`, `[T]` or `dyn A` of another crate's trait or with an associated type, and `type Target = [T]`. Each such impl is accepted only where it maps one to one onto an impl for the reference. Where it would change which impl runs (`Index::Output = str`, `ToOwned`), it is refused. | Its allocator and vectored writes | 48 / 18 | 20 | 58 | 36.0% | 26% |
| 5 | `Simd<T, N>` lowered to LLVM vectors, not lane by lane, on the LLVM back end. Its MIR is unchanged, so Rattle's back ends keep their lowering. | Its SIMD speed | none | 5 | 63 | 36.0% | 26% |
| 6 | `union`. A new definition kind with every field at offset 0, which the layout code already does for enum payloads. Reading a field is `unsafe`, as in Rust, and a field with a destructor must be `ManuallyDrop`. A read is a reinterpretation of bytes, so it is proved by hand. Unblocks `memchr`, and through it the regex stack. | `memchr` | 26 / 10 | 4 | 67 | 42.0% | 29% |
| 7 | C variadic declarations. `fn open(path: *const c_char, flags: c_int, ...)` lowers to a `varargs` call on LLVM. On Rattle's back ends, a call passes integer and pointer arguments by the System V convention, with `%al` set to 0, the count of vector registers it uses. A float argument is refused there. | `libc` | 18 / 6 | 3 | 70 | 45.5% | 31% |
| 8 | The cheap corpus causes: `serde_core`'s modules inside a macro, `Drop` bounds, `include!`, `log`'s `Location`, the syntax gaps (bare 2015 trait objects, an impl for a `dyn`), `u128` const generics, `repr(C)` and `repr(u8)` on enums, and `repr(packed)`. Also a `final` std method that a crate overrides, which is refused with a message naming the method, never silently rerouted. | `same-file` | 54 / 21 together | 22 | 92 | 60.0% | 38% |
| 9 | Procedural macros and `danger vendor`. Each macro runs in a sandbox with rustc's toolchain, on every build that changes its input, cached by an input hash. `danger vendor` resolves a `Cargo.toml` as `scripts/corpus/lock.py` does, and pins sources by sha256. | `thiserror` | 49 / 19 | 20 | 112 | 73.5% | 45% |
| 10 | Trait resolution gaps, fixed one typeck message at a time | | 38 / 10 | 10 | 122 | 91.5% | 54% |
| 11 | Constants that depend on generic parameters, as functions of the parameter at monomorphization, as `constants_as_methods` already does | | 16 / 8 | 5 | 127 | 97.5% | 57% |
| 12 | Build scripts, run in step 9's sandbox. `RUSTC` points at a probe shim that answers as Danger, so a build script's version and feature probes describe Danger, not rustc. Its `OUT_DIR` files and `cargo:rustc-cfg` lines are kept. One that links native code is refused. | | 5 / 1 | 5 | 132 | 100.0% | 58% |

## What each step must keep

- **Release speed.** A step that doesn't use a feature leaves every program's release code byte
  for byte the same, and `scripts/unchanged.sh` checks this before each push. A feature that
  costs speed is refused, never slowed down.
- **No silent change of meaning.** A case where the dialect would run different code than rustc is
  refused, not rerouted. Each feature gets a differential test against rustc on every back end it
  supports.
- **What a verdict covers.** A crate built through these steps is unproved. Its unsafe code, like
  `union`, `static mut` and raw pointers in `memchr`, `smallvec` and `hashbrown`, gets a verdict
  only from a hand proof. A hand proof has to be redone when the vendored version changes. The
  LLVM back end also assumes that such code obeys Tree Borrows, which nothing checks. Proving
  third-party unsafe code is not in these estimates. Each such crate needs its own estimate before
  its verdict is promised.
- **Back-end reach.** Steps 2, 3 and 7 keep programs that check for features at run time working
  on Rattle's back ends. A program that uses an intrinsic, `asm!` or a float variadic without a
  check runs only on LLVM. The programs metric reports results per back end, so such a loss shows.

## The answer, and what it rests on

How long until an existing Rust program runs with Danger depends on the program:
- **A single-file program with no dependencies:** today, if it is in the dialect's reach. 79% of
  the programs measured run identically on rustc and both back ends.
- **gzippy:** after steps 1 to 5, about 13 agent-weeks. Its port tree already builds and runs with
  stubs ([gzippy-port.md](gzippy-port.md)); these steps replace the stubs.
- **A typical crate from crates.io:** about 26 agent-weeks of serial work for 58–100% of the top 200
  to compile. Steps that touch different passes can run in parallel.

Every estimate is a judgment, not a measurement. The corpus delta after each step is the
measurement. After steps 1 and 4, replace the "expected" ratio with the measured one.
