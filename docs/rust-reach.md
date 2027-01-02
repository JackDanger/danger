# Rust reach: running existing Rust with Danger

How much existing Rust compiles and runs with Danger's own compilers (`rattle`, `rattle-o3` and `llvm`), how
that is measured, and how Cargo packages, build scripts and procedural macros are built. With
`--backend rustc` a package builds as it does under Cargo.

## How reach is measured

| Script | What it checks | Where the result is |
|---|---|---|
| `scripts/corpus.sh run` | Each crate of `corpus/crates.lock` compiled as a library, unproved, on the fork's dev compiler: the top 200 crates on crates.io by recent downloads, with their dependencies resolved for x86-64 Linux | [corpus/report.md](../corpus/report.md) |
| `scripts/corpus.sh one <crate>` | Compiles a single crate from the lock (plus its already-compiled dependencies) in ~1–2 seconds for tight dialect iteration | stdout |
| `scripts/corpus.sh diff <old> <new>` | Diffs two `results.jsonl` snapshots by newly passing, regressed, and shifted-cause crates | stdout |
| `scripts/programs.sh` | Each single-file program: `bench/*.rs`, the fork's `tools/mir-llvm/tests/programs/*.rs` and its single-file tests, built with `rustc -O`, Rattle O3 and LLVM, and compared by output and exit status | [corpus/programs.md](../corpus/programs.md) |
| `scripts/unchanged.sh` | Programs built by two compilers, before and after a change | Its exit status: the Rattle O3 executable, the MIR and the LLVM IR must be byte for byte the same |

What the corpus number does and doesn't say:
- **It is fast and runs nothing:** no build script, procedural macro, test or Cargo.
- **It counts libraries that compile, not programs that run.** A crate that compiles type-checks
  and lowers, unproved. Nothing yet runs its tests, and no verdict covers it. Of the crates that
  compile, 7 `windows_*` crates, `windows-targets` and `cfg_aliases` are empty on Linux.
- **Its headline counts procedural macro crates.** Those 15 never compile with Danger by design.
  The report's second headline leaves them out.
- **Build scripts never run,** so a `cfg` that a crate's build script would print is off. 30 of
  the top 200 have one.
- **Its unlock counts are upper bounds.** A crate's *first cause* is the first error its compile
  gives, and fixing that can reveal another cause behind it. "Alone" counts the crates left with no
  *known* blocker.
- **The lock is frozen.** Re-locking changes both the denominator and the versions, so report it as a
  change of its own.

## What blocks the corpus

**100 of the top 200 crates compile (50.0%)** as libraries, unproved and without Cargo: 100 of 185 (54.1%)
without the procedural macro crates, which run at build time. Of the single-file programs, 99 of 126
(78.6%) build and run the same on rustc, Rattle O3 and LLVM.
[corpus/report.md](../corpus/report.md) lists each crate with its first cause, and ranks the causes by how many
crates they block. The largest:

- **Procedural macros and build scripts.** The plain run executes neither. `scripts/corpus.sh run --cargo`
  does, as `danger build` does.
- **Generic structs over `dyn Trait`** and custom types without a size: `anyhow`, `lock_api`, `phf_shared`.
- **`final` methods of `std` that a crate overrides** (`fmt::Write::write_fmt`, `io::Write::write_fmt`). They are
  not rerouted, since that would change which code runs.
- **Linux without libc:** `io::Error::last_os_error()`, and calls with C variadics (`libc::syscall`, `fcntl`).

## The small tier

The Rust dialect accepts the first four, and `std` has the call in the last row. A `.rt` file refuses each of
the four.

| Feature | Semantics in the dialect | Backends | Proofs |
|---|---|---|---|
| `static mut` | A static in writable memory whose place is behind a `*mut`. Naming it needs `unsafe`, except under `&raw`, and it need not be `Sync`. | Both, with no new lowering: it is the static's address, as for any static | Code that touches one is proved by hand, as raw-pointer code is |
| `include_bytes!` | A `&'static [u8; N]` of the file's bytes, read with the source, from a literal path | Both: it is a byte string | Unchanged |
| `#![crate_name]`, `#![crate_type]` | Erased: the build names the crate and its kind | Both | Unchanged |
| `extern "C" { .. }` before edition 2024 | `unsafe extern "C"`, as Rust had it | Both | Its declarations are assumed, as with `unsafe extern` |
| `os::linux::sched_setaffinity` | A generated system call whose test allows only the calling thread and a mask that is not null | Both | Its contract is generated with the rest of the table |

### `asm!`, `repr(C)` on enums, `union` and `repr(packed)`

The dialect reads all of these. The differential programs are `inline_asm.rs`, `global_asm.rs`,
`c_enums.rs`, `unions.rs` and `packed.rs` under `tools/mir-llvm/tests/programs`.

| Feature | Meaning | Backends | What a verdict covers |
|---|---|---|---|
| `repr(C)`, `repr(C, uN)` on an enum without fields | A 32-bit tag, or the written one, through MIR's existing tag layout | Both | Unchanged. It needs no new proof |
| `repr(C)` on an enum with fields | MIR's `c_payloads` form: a tag, and then every variant at one offset, as C's union of them | Both | Unchanged |
| `asm!`, `global_asm!` | LLVM inline or module assembly with rustc's x86-64 constraints and options. A `const` must be an integer literal, and `sym` is refused | LLVM. On Rattle's backends, reaching an `asm!` aborts, so a path that checks for the feature first still runs | Nothing after an `asm!`: MIR sees an abort there. The assembly is trusted, as LLVM is |
| `union` | MIR's `overlaid` form: each field a variant at offset 0, no tag or niche, and any bytes are a value. A field read reinterprets bytes, in `unsafe` | Both | A field read is proved by hand |
| `repr(packed)`, `packed(n)` | MIR's `pack`: field alignment capped before placement. A reference to an unaligned field is refused, and a field read or write goes through MIR's `Unaligned` projection | Both | Unchanged for code that doesn't name a packed field |

`asm!` is written down to the type system. The expander turns each call into a call of
`core::inline_asm::block`, whose type argument spells out the template, options and operands.
mir-llvm replaces that call, so MIR, the borrow checker and the proofs are unchanged. MIR's
`Repr` has `pack` and `form`, defined in `Layout/Rules.antt`.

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
| `cargo:rustc-link-lib` | Linked by `--backend llvm --unproved`, and by `--backend rattle` on x86-64. Refused with `--verdict` |

The fork's `cargo_options_test` covers `--cfg` and `--extern`.

### Procedural macros

A procedural macro crate is compiled by the host's rustc as an ordinary library, its
`#[proc_macro_derive]`, `#[proc_macro_attribute]` and `#[proc_macro]` attributes taken off, and
linked into an expander program. Its `proc_macro` is a shim that re-exports proc-macro2's pure-Rust
implementation; syn and quote are compiled against the same shim, and proc-macro2 without its
`proc-macro` feature. So a macro's entry point takes the same `TokenStream` that syn parses, and
its `.into()` is the identity. The expander reads requests on its standard input and answers each
with the macro's output as text (`crates/dangerc/src/cargo/host/mod.rs`).

This route needs nothing unstable from rustc. A rustc proc-macro dylib speaks
`proc_macro::bridge`, whose ABI changes with every rustc. Driving the dylibs would mean
rust-analyzer's `proc-macro-srv` protocol, which is tied to each version too. A `cargo expand` step
was also rejected: `-Zunpretty=expanded` needs nightly and expands every macro, `format_args!`
included, into rustc's internal library API, which the fork's `std` doesn't have.

The rewriter (`crates/dangerc/src/cargo/rewrite/mod.rs`) runs before the fork's parser sees a file. It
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
  patch to `fallback.rs` (`HYGIENE_PATCH` in `host/templates.rs`). `Span::mixed_site()` becomes a span of its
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
  loud.
- **A package rustc rejects stops at `cargo check`.**
- **Native code** from a build script is refused with `--verdict`.
- **No verdict by default.** Pass `--verdict` for one ([Cargo proof scope](backends.md#cargo-proof-scope)).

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

## What a new feature must keep

- **Release speed.** A change leaves the release code of every program that does not use the
  feature byte for byte the same, and `scripts/unchanged.sh` checks this before each push. A feature that
  costs speed is refused, never slowed down.
- **No silent change of meaning.** A case where the dialect would run different code than rustc is
  refused, not rerouted. Each feature gets a differential test against rustc on every backend it
  supports.
- **What a verdict covers.** A crate built without `--verdict` is unproved. Its unsafe code, like
  `union`, `static mut` and raw pointers in `memchr`, `smallvec` and `hashbrown`, gets a verdict
  only from a hand proof. A hand proof has to be redone when the vendored version changes. The
  LLVM backend also assumes that such code obeys Tree Borrows, which nothing checks.
- **Back-end reach.** A program that checks for a CPU feature at run time works on Rattle's backends too. One
  that uses an intrinsic, `asm!` or a float variadic without a check runs only on LLVM. The programs metric reports results per backend, so such a loss shows.

## Published crates

`danger build` compiles a published crate from the source that Cargo downloads and edits none by the
crate's name. If a crate uses Rust that the front end does not read, teach the front end the form.
