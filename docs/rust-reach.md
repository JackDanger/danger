# Rust reach: running existing Rust with Danger

How much existing Rust compiles and runs with Danger, how that is measured, and the ordered plan to
raise it. Each item says what it unlocks in the corpus, what it does for the
[gzippy port](gzippy-port.md), how it would be built, and what it costs.

## How reach is measured

| Script | What it checks | Where the result is |
|---|---|---|
| `scripts/corpus.sh run` | Each crate of `corpus/crates.lock` compiled as a library, unproved, on the fork's dev compiler: the top 200 crates on crates.io by recent downloads, with their dependencies resolved for x86-64 Linux | [corpus/report.md](../corpus/report.md) |
| `scripts/corpus.sh one <crate>` | Compiles a single crate from the lock (plus its already-compiled dependencies) in ~1–2 seconds for tight dialect iteration | stdout |
| `scripts/corpus.sh diff <old> <new>` | Diffs two `results.jsonl` snapshots by newly passing, regressed, and shifted-cause crates | stdout |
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

At the fork's initial `fork/danger` baseline of 2026-12-20, **32 of 200 crates compiled (16.0%)**;
leaving out the 15 procedural macro crates, 32 of 185 (17.3%). Of the single-file programs, 99 of
126 (78.6%) built and ran identically on rustc, Rattle O3 and LLVM.

**Current measured corpus reach (2026-12-23, unproved library compile without Cargo):**
- **100 of 200 top crates compile (50.0%)** — **100 of 185 non-proc-macro crates (54.1%)**, and **118 of 238** resolved crates in `corpus/crates.lock` (up from 99/200, 86/200 = 43.0%, 71/200 = 35.5%, 61/200 = 30.5%, and 32/200 = 16.0% initial baseline).
- **Newly compiling since the 86/200 snapshot:** **`bytes`** (#50), **`http`** (#51), **`futures-task`** (#63), **`either`** (#66), **`http-body`** (#75), **`tracing-core`** (#91), **`writeable`** (#99), **`webpki-roots`** (#131, via passing `--extern` for Cargo-renamed deps in `scripts/corpus/run.py`), **`tower-http`** (#178), **`http-body-util`** (#181), plus **`mime`** and **`rustls-native-certs`** (deps; `dyn` supertrait ambiguity fallback to `in_scope` in `typeck/src/checker/methods/{probing,search}.rt`); **`cc`** (#30) and **`parking_lot_core`** (#73) also pass standalone.
- **Known regression to fix:** **`aho-corasick`** (#46, 1 error in `src/nfa/contiguous.rs:826` `from_fn` lifetime) cascaded into **`regex-automata`** (#43) and **`regex`** (#53).

**Earlier wave (2026-12-21, 86/200 = 43.0%):**
- **Newly compiling in this wave (+15 top-200 crates, +16 total including `simdutf8`):**
  - **Regex & string-search stack:** **`memchr`** (#17), **`regex-automata`** (#43), **`aho-corasick`** (#46), **`regex`** (#53), **`heck`** (#39), plus **`simdutf8`** (dep).
  - **Async / `Pin` stack:** **`futures-core`** (#59), **`futures-channel`** (#93), **`futures-sink`** (#95), **`futures-io`** (#125), **`sync_wrapper`** (#172).
  - **Collections, crypto & custom DSTs:** **`smallvec`** (#33), **`tinyvec`** (#140), **`zeroize`** (#106), **`const-oid`** (#117), **`rustls-pki-types`** (#156).
  - Four more crates moved from `dependency` to `front`: **`parking_lot_core`** (#73), **`webpki-roots`** (#131), **`nom`** (#161), and **`rustls-native-certs`** (dep).
- **What landed in this wave (zero runtime overhead, zero new lang items):**
  - **Stand-in lifetime splitting & `Into<Target>` stand-ins:** `core::slice::stand_in_slice` and `core::str::stand_in_str` (`#[inline(always)] retype`) split the stack borrow lifetime from the slice/str data lifetime for `?Sized` stand-in parameters when the return type cannot hide a stack address (`memchr` #17), extended to mutable wide stand-ins (`&mut dyn` / `&mut [T]`, `rustls-pki-types` #156) and bare `I: Into<Target>` parameters whose `Target` implements `From<&H>` for `H: ?Sized` with plain library bounds (`regex` #53).
  - **Deferred open-path deref coercion:** `&?0 -> &str` / `&[T]` coercion defers `DerefStr` / `DerefSlice` for unresolved open-path bindings such as `let p = Arc::from(s); build(&p)` (`regex` #53).
  - **Custom `#[repr(transparent)]` slice DST structs:** `CustomDstRef`/`CustomDstMut`/`CustomDstConstPtr`/`CustomDstMutPtr`, orphan-rule transparency, `AsCustomDst`/`AsMutCustomDst`/`BorrowCustomDst`/`BorrowMutCustomDst`, `LoosePartialEqCustomDst`/`LoosePartialOrdCustomDst`, slicing/casting/coercion, and direct `std::fmt` impls (`const-oid` #117).
  - **Generic `Pin<P>` & pinned methods:** `Pin<P>` fallback to `PinRef<P>`, `Future` for `PinRef<P>` and `AssertUnwindSafe<F>`, `Pin::{get_ref, get_mut, get_unchecked_mut, map_unchecked, map_unchecked_mut, as_deref_mut}`, `Pinnable::new_unchecked`, and value-receiver probing on `&pin mut T` (`futures-core` #59, `futures-channel` #93, `futures-sink` #95, `futures-io` #125, `sync_wrapper` #172).
  - **Unsized slicing, indexing & trait dispatch:** `SliceIndexOf` (`smallvec` #33), `IndexSlice`/`IndexStr` (`regex` #53), `index_by_unsized_impl` with reborrow for `&mut [T]` indexing (`aho-corasick` #46, `regex-automata` #43), `&mut [][..]` promotion to `core::slice::views::empty_mut()`, `probe_forms` disambiguation for `LoosePartialEq`/`LoosePartialOrd` vs slice/str forms (`tinyvec` #140), `unsized_methods` where-bound filtering + `asm!` `from_ref().cast::<()>()` barrier allowlist (`zeroize` #106), `Self::Owned -> String` for `RefStr` (`heck` #39), `Box<dyn Fn* + ... + UnwindSafe/RefUnwindSafe>` in `std::panic`, `#[target_feature]` on `unsafe fn` in trait impls, `cfg_select!`, 128-bit shifts, `drop_in_place_slice`, `as_ref_unchecked`/`as_mut_unchecked`, and 6 AVX2 intrinsics (`_mm256_{alignr,permute2x128,testz,unpacklo_epi8,unpackhi_epi8,extract_epi64}`).
- **Earlier waves (32/200 → 71/200):** wide raw pointers (`*const`/`*mut [T]`, `str`, `dyn`), `NonNull<[T]>`, `&mut str`/`Path`/`OsStr`/`CStr`, `Cell::from_mut` slice-of-cells, `impl Trait for dyn ...`, `rand_core` (#4), `windows-sys` (#10), `libc` (#13), `itoa` (#23), `log` (#29), `once_cell` (#32), `autocfg` (#36), `zmij` (#41), `foldhash` (#42), `find-msvc-tools` (#48), `pin-project-lite` (#49), `typenum` (#54), `num-traits` (#55), `miniz_oxide` (#57), `errno` (#64), `version_check` (#65), `slab` (#68), `percent-encoding` (#71), `form_urlencoded` (#112), `lazy_static` (#114), `httparse` (#144), `clap_lex` (#155), `flate2` (#157), `num-integer` (#175), `bit-vec` (#188), `ipnet` (#194), `tower-layer` (#196), `anstyle-parse` (#199).

**Cargo-mode reach, measured 2026-12-23 (`corpus.sh run --cargo --fast 30`, unproved library builds that also run build scripts and procedural macros): 15 of 30 (50.0%).** The misses name their first causes in the per-crate rows of the run's report; `run --cargo` without `--fast` covers the full lock.


Remaining highest-leverage blockers (see [corpus/report.md](../corpus/report.md) for the live breakdown):
- **Single-error / quick-win hub crates:** `cc` (#30, 1 error: `BoxOsStr: Borrow<RefOsStr>`), `anyhow` (#70, 1 error: generic struct parameterized by `dyn StdError`), `parking_lot_core` (#73, `Atomic<*mut T>::fetch_byte_sub`), `winnow` (#35, `BStr`/`Bytes` custom DST inference).
- **`final` std method overrides (`fmt::Write::write_fmt` / `io::Write::write_fmt`):** blocks `bytes` (#50, 13 transitive dependents), `either` (#66, blocks `itertools` #19), and `anstream` (#198); intentionally not silently rerouted without preserving rustc dispatch semantics.
- **Generic structs parameterized by `dyn Trait` / custom non-transparent DSTs:** `anyhow` (#70, `Ref<dyn StdError>`), `socket2` (#40), `lock_api` (#74), `litemap` (#94), `phf_shared` (#183).
- **Build-script `OUT_DIR` `include!` (non-Cargo corpus sweep):** `serde_core` (#28, 1 error) and `cpufeatures` (#11, 1 error); already handled under Cargo builds (`danger build`).
- **Standalone Linux `std` without libc:** `io::Error::last_os_error()` (blocks `mio` #56, `socket2` #40, `signal-hook-registry` #165) and C variadic calls (`libc::syscall` / `fcntl` in `getrandom@0.2`, `socket2`, `mio`).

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

## Cargo, build scripts and procedural macros

`danger build` and `danger run` use Cargo for ordinary Rust workspaces.
With a Rattle or LLVM backend they accept a `Cargo.toml` or project directory.
The following steps describe those alternate builds.

### What runs where

| Part | Done by | Where |
|---|---|---|
| Resolution and features | `cargo metadata --filter-platform x86_64-unknown-linux-gnu` | Here |
| Sources | Cargo resolves the source paths and fetches missing packages according to the selected dependency options | Cargo’s cache and local package paths |
| Build scripts | `cargo check`, which compiles and runs every build script with Cargo's environment (`OUT_DIR`, `DEP_*`, the profile) and reports what each printed | Here |
| Procedural macros | rustc compiles each macro crate into an expander, which the rewriter calls | Here |
| Every crate of the program | The fork: `rattle build` for `rattle` and `rattle-o3`, or `interface` and `mir` per crate and mir-llvm for `llvm` | The build host, through `scripts/cargo-build.sh` |

Use `--locked` to require an existing up-to-date lockfile, `--offline` to prevent
Cargo downloads or `--frozen` for both. The host runs `cargo check` with the
lockfile from metadata. Danger stages the selected crates for the compiler
without creating a second dependency tree. The remote compiler still
needs its configured connection when Cargo works offline.

### What Cargo's choices become

Each crate of the program gets a name of its own in the fork's build: its crate name, or, when two
versions of it are in the graph, the name and the version. The fork options carry the rest:

| Cargo | The fork |
|---|---|
| An enabled feature | `--feature CRATE/NAME` |
| A build script's `cargo:rustc-cfg=name` or `name="value"` | `--cfg CRATE/NAME` or `--cfg CRATE/NAME="VALUE"`, new in the fork; a `feature` cfg becomes `--feature`. A cfg that names something the target fixes, such as `target_os`, is refused. |
| A dependency renamed by `package =`, or a second version of a crate | `--extern CRATE/ALIAS=NAME`, new in the fork: the source's name for the dependency |
| `cargo:rustc-env`, `OUT_DIR`, `CARGO_PKG_*`, `CARGO_MANIFEST_DIR` | `--env CRATE/NAME=VALUE`. `OUT_DIR` points at a copy of the build script's output inside the crate. |
| The edition; `--release` | `--edition`; `--no-debug-assertions` on every crate |
| `cargo:rustc-link-lib` | Refused: Danger's back ends link no native code |

The fork's `cargo_options_test` covers `--cfg` and `--extern`.

### Procedural macros

A procedural macro crate is compiled by the host's rustc as an ordinary library, its
`#[proc_macro_derive]`, `#[proc_macro_attribute]` and `#[proc_macro]` attributes taken off, and
linked into an expander program. Its `proc_macro` is a shim that re-exports proc-macro2's pure-Rust
implementation; syn and quote are compiled against the same shim, and proc-macro2 without its
`proc-macro` feature. So a macro's entry point takes the same `TokenStream` that syn parses, and
its `.into()` is the identity. The expander reads requests on its standard input and answers each
with the macro's output as text (`crates/dangerc/src/cargo/host.rs`).

This route needs nothing unstable from rustc. A rustc proc-macro dylib speaks
`proc_macro::bridge`, whose ABI changes with every rustc. Driving the dylibs would mean
rust-analyzer's `proc-macro-srv` protocol, which is tied to each version too. A `cargo expand` step
was also rejected: `-Zunpretty=expanded` needs nightly and expands every macro, `format_args!`
included, into rustc's internal library API, which the fork's `std` doesn't have.

The rewriter (`crates/dangerc/src/cargo/rewrite.rs`) runs before the fork's parser sees a file. It
finds a `#[derive]` entry, an attribute on an item and a `name!(..)` call, and treats a name as a
procedural macro only when it resolves to one. It resolves names through a path, a `use`, a glob
or the root's `#[macro_use] extern crate`, to a macro that a procedural macro crate exports and that
the crate reaches by its dependencies. Everything else is left for the fork.

A derive sees its item configured as rustc gives it, with `cfg` and `cfg_attr` evaluated by the
fork's rules for that crate (`cargo/cfg.rs` mirrors `conditions.rt`). Its output follows the item,
and its helper attributes are taken off the item. An attribute macro's output, and a call's,
replace them. A call in an expression is bracketed. Each output is scanned again, up to 64 levels.
An item whose `cfg` fails is not expanded. A macro that panics or fails becomes a `compile_error!`
where it was, so the fork reports it only if it compiles that code. The rewriter also splices in
`include!` of a literal path or of `concat!(env!("OUT_DIR"), ..)`. It points `include_str!` and
`include_bytes!` of an `OUT_DIR` file at the copy, because the fork reads only files inside the
crate.

### Hygiene

Token streams cross the pipe as text, and text has no syntax contexts. The expander keeps rustc's
`mixed_site` hygiene by renaming:
- **The mark.** The host's copy of proc-macro2 is compiled with `span_locations` and a five-line
  patch to `fallback.rs` (`HYGIENE_PATCH` in `host.rs`). `Span::mixed_site()` becomes a span of its
  own, and `resolved_at` and `located_at` carry it as rustc does. `call_site()` and every span
  read from the input stay as they were.
- **The renaming.** When the expander writes an output, an identifier with the definition-site
  mark that could name a local becomes `NAME__danger_hygiene_N`. N numbers the expansion within
  its crate, so every use in one expansion agrees and no source can name it. Under `mixed_site`,
  rustc resolves locals and labels at the definition site, where none of the caller's are
  visible. A fresh name has the same effect.
- **What keeps its name.** rustc resolves these at the call site under `mixed_site`: a path's
  segment next to `::`, a field or method after `.`, a macro's name before `!`, and keywords.
- **No silent change.** A marked identifier that rustc would resolve at the call site and that is
  renamed anyway, such as a type, a function or a struct field the caller names, no longer
  resolves. The fork then reports an error, and never picks a different binding.

Refused, with the reason as a `compile_error!` at the call:
- **A label or lifetime** that the output writes both with the definition-site mark and at the
  call site. Danger keeps labels' names, so it can't keep the two apart.
- **A format string with the definition-site mark** whose implicit capture (`{name}` or
  `{name:..}`) names a renamed local. A string's contents can't be renamed safely.
- **A proc-macro2 whose `fallback.rs` differs from the patch.** All its expansions are refused.
  1.0.106 and 1.0.107 match.

`Span::def_site()` needs proc-macro2's `procmacro2_semver_exempt`, which the host build doesn't
set. A macro that calls it fails to compile on the host, which is loud.

### What it doesn't do yet

Each fails loudly: the fork refuses an unknown derive or attribute, or reports the
`compile_error!`.

- **A procedural macro that `macro_rules!` writes, or that a `macro_rules!` call's arguments
  hold**, as `bitflags! { #[derive(Serialize)] .. }` does, is not expanded. The fix is for the fork
  to call the expander itself, through the same pipe protocol, when its own expansion meets one.
- **Over-renaming.** A macro that gives `mixed_site` to an item the caller then names, such as
  a type, function or field, fails where rustc accepts it ("Hygiene" above).
- **Spans.** A macro that reads locations (`Span::start`, `source_text`) gets none.
- **Name resolution is per file, not per module.** A `use` in one module counts for the whole
  file. A name that two reachable macro crates export at the same distance is an error that asks
  for a path.
- **Features are Cargo's union.** `cargo metadata` reports the features the whole graph enables.
  Cargo's resolver 2 can build a crate for the program with fewer features than for the host.
- **Build-script probes ask the host's rustc.** Their cfgs describe rustc, so the code they pick
  is the code rustc builds. Where the fork lacks what that code uses, the fork refuses it. That is
  loud, and it is the reason the plan's probe shim is not built.
- **A package rustc rejects stops at `cargo check`.**
- **Native code** from a build script is refused.
- **No verdict.** A Cargo build is unproved, as "What a verdict covers" below explains.

### What the build trusts

In the terms of [power.md](power.md):
- **The build machine.** Build scripts and procedural macros run here with the user's privileges,
  unsandboxed, as they do under `cargo build`. A malicious one can do anything the user can. Danger
  adds no sandbox, and claims none.
- **The program's meaning.** A macro's output is source text that the fork parses, resolves,
  type-checks and borrow-checks like any other. A build script's cfgs, environment and files are
  inputs like the source. Neither can weaken a check the fork makes of the code it is given.
- **Fidelity to rustc.** Danger trusts the rewriter and the expander to hand the fork what rustc
  would have compiled: which calls are procedural macros, how a derive's input is configured, and
  where output is spliced, and the renaming that keeps hygiene. A bug there changes meaning
  against rustc, never what the fork checks. Hygiene is designed to change nothing silently, and
  the cases it can't keep are refused.

### Expected corpus effect (an estimate)

The baseline is 32 of 200 (16.0%). `scripts/corpus.sh` compiles crate by crate without Cargo, so
it can't see this work. `scripts/corpus.sh run --cargo`, written and not yet run, measures it. It
builds each top-200 crate with `danger build --lib`, as the only dependency of an empty package,
into `corpus/cargo/`.

The table below lists procedural macros as a blocker of 49 crates, 19 of which have no other known
blocker, and build scripts as a blocker of 5 crates, 1 of them alone. Renames and second versions
block only crates that are also behind other causes, such as the rustls stack. The upper bound is
therefore 32 + 19 + 1 = 52 of 200 (26%). With the plan's assumption that a step yields half its
upper bound, the expected figure is 42 of 200: **about 21%, between 19% and 26%**. Leaving out the
15 procedural macro crates, which run on the host and never compile with the fork, it is 42 of 185
(23%). This is an estimate. It holds only once the integration build passes, and the `--cargo`
corpus run is the measurement. That run resolves each crate afresh, so its dependencies may be
newer than `corpus/crates.lock`'s.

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
| 9 | Procedural macros and Cargo dependency resolution. Each macro runs on the host in an expander that rustc compiles, unsandboxed as under Cargo. Expanders and their libraries are cached by an input hash. | `thiserror` | 49 / 19 | 20 | 112 | 73.5% | 45% |
| 10 | Trait resolution gaps, fixed one typeck message at a time | | 38 / 10 | 10 | 122 | 91.5% | 54% |
| 11 | Constants that depend on generic parameters, as functions of the parameter at monomorphization, as `constants_as_methods` already does | | 16 / 8 | 5 | 127 | 97.5% | 57% |
| 12 | Build scripts, run by `cargo check` and written with step 9. Their probes ask the host's rustc, so the code they pick is the code rustc builds; the fork refuses what it lacks. Their `OUT_DIR` files, `cargo:rustc-cfg` and `cargo:rustc-env` lines are kept. One that links native code is refused. | | 5 / 1 | 5 | 132 | 100.0% | 58% |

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
- **Incremental Rust → Danger adoption (mixed `.rs` + `.dg` in one Cargo project):** tracked as
  **F4** in [rattle-fork.md](rattle-fork.md), scheduled immediately once multi-module `.dg` lowering
  and the F3 explorer are ready so Rust teams can port one module at a time and get `danger check`
  and `antt` verdicts while the full Cargo project still compiles.

Every estimate is a judgment, not a measurement. The corpus delta after each step is the
measurement. After steps 1 and 4, replace the "expected" ratio with the measured one.

## Source patches

Some published crates use Rust the front end does not read yet. `danger build` compiles a patched
copy of those, from `crates/dangerc/src/cargo/patches.rs`:
- **A patch names its packages** and runs on nothing else. A program's own code is never edited by
  text, whatever its strings contain.
- **`PATCHED` lists the versions** whose source each package's patches match. A build prints the
  patched packages, and says so when it meets a version that is not listed.
- **To add one,** gate the replacement with `matches!(package, ..)` and add the version to
  `PATCHED`. Prefer teaching the front end the form: a patch helps one crate, the front end all.
- **To check a change to the patches,** stage one project with the old and the new `danger`
  (`DANGER_UNIT_CACHE=off`, `build -v`), and compare the two `prepared/units` folders.
