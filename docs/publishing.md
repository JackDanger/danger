# Publishing Danger

## Native CLI releases

The [native release workflow](../.github/workflows/release.yml) builds the public CLI, Rust checker runtime, examples and precompiled demo for five platforms. These archives do not bundle Rattle or its proof kits. For installation and supported platforms, see [Install Danger](installation.md).

1. Run `gh workflow run release.yml --ref main -f version=X.Y.Z` with an unused release number after testing the intended commit on `main`.
2. Verify that the [published release](https://github.com/JackDanger/danger/releases) contains each archive and `SHA256SUMS`. Download and verify all five archives. The [Homebrew workflow](../.github/workflows/homebrew.yml) tests and updates the tap separately.
3. Pin the version and the SHA-256 of the published `SHA256SUMS` file in both `install.sh` and `install.ps1`. Test a fresh installation and `danger demo` before pushing the installer changes.

## Historical checklist for a bundled Rattle toolchain

The remaining notes predate public CLI releases. They record open distribution questions and the original plan for `scripts/release.sh`. They do not describe the current CLI installer. The separate bundled-toolchain script still requires `--go-ahead`.

## Licenses

### The fork

The fork, `danger-rattle`, is Rattle, which Anthropic PBC publishes under the Apache License 2.0.
Its top-level `LICENSE` is that license, and its `NOTICE` reads "Rattle, Copyright 2026 Anthropic
PBC" and names the third-party notices in `rattle/NOTICE`, `antt/NOTICE.md`,
`antt/mathlib/NOTICE.md` and `x86-model/`. Apache 2.0 section 4 sets what any redistribution of
the fork, in source or as the prebuilt toolchain, must do:

- [ ] **Keep the license and the NOTICE.** Every copy carries `LICENSE` and the `NOTICE` file
  unchanged, and the third-party notices it names. `release.sh` copies the fork's `LICENSE`,
  `NOTICE`, `rattle/NOTICE`, the AnTT notices and every license or notice file under a
  `third_party` folder into each archive's `share/doc/danger/rattle/`. Confirm that set is
  complete for a binary distribution: the compiler, the proof kits and the standard library are
  all in the x86-64 archive, and the library is compiled into every program a user builds.
- [ ] **Mark the changes.** Section 4(b) requires each modified file to carry a prominent notice
  that it was changed. Against `anthropics/rattle` at the fork's merge base (3237c1496), the fork's
  `danger` branch modifies 150 files and adds 191, and no modified file states that it was
  changed. Decide the form: a
  line in each modified file's header, a change log at the fork's top level that lists the
  changed files, or both.
- [ ] **Attribute the new files.** Eighteen of the files the fork adds begin with Rattle's header,
  `Copyright 2026 Anthropic PBC`, though they were written for Danger. Decide whose copyright line
  each new file carries, and under what license.
- [ ] **Add to the NOTICE, or not.** Section 4(d) allows a redistributor to add its own
  attribution notices to `NOTICE`, beside Anthropic's text, which must stay. Decide whether the
  fork's `NOTICE` names Danger's work.
- [ ] **Vendored runtime code.** `tools/mir-llvm/runtime` vendors musl (MIT, `musl/COPYRIGHT`),
  LLVM's compiler-rt and libunwind (each with its `LICENSE.TXT`, Apache 2.0 with LLVM
  exceptions). Their objects are linked into every LLVM build a user makes. Confirm the archive
  ships those license files (it ships the whole `runtime` folder) and decide what a user's binary
  needs to carry.
- [ ] **Trademarks.** Apache 2.0 section 6 grants no right to Anthropic's or Rattle's names.
  Decide how the README and the fork describe their relation to Rattle and Anthropic.

### Danger

- [ ] **Choose Danger's license.** The repository has no `LICENSE` file, and Danger has no license
  yet. One fact to weigh: the workspace's `Cargo.toml` already says `license = "Apache-2.0"` and
  both crates inherit it, so the package metadata states a license the project has not chosen.
  `release.sh` drops that line from the copy of `danger-rt` it ships, and ships no Danger license
  at all. Once chosen: add `LICENSE`, make the `Cargo.toml` field match, and have `release.sh` put
  the file in `share/doc/danger/`.
- [ ] **Decide file headers** for Danger's own sources, if any.
- [ ] **The proofs in `proofs/`** are checked by AnTT, which CI builds from `anthropics/rattle`.
  Confirm nothing in them is copied from Rattle's sources, or carry its notice if it is.
- [ ] **The examples** port published algorithms (Vyukov's queue, Paxos, Safra's termination
  detection, epoch reclamation as in crossbeam-epoch, the alternating bit protocol). They cite
  their sources in their headers and copy no code. Confirm nothing more is owed.

## The name

- [ ] **"Danger" is taken in this space.** Danger (danger.systems) is a widely used code-review
  automation tool, with a Ruby gem `danger`, an npm package `danger` (Danger JS), a Swift version,
  a `danger` organization on GitHub, and a `Dangerfile` convention, so the package name `danger`
  is taken in those registries. The `danger` command that `install.sh` puts on PATH would collide with Danger JS's
  `danger` on a machine with both. Decide whether to keep the name, qualify it (as the command,
  the crate names, the file extension `.dg` and the repository name), or rename before anything
  is public. Renaming later costs more: the command, `.dg`, `dangerc`, `danger-rt`, the `danger`
  branch of the fork, `std::danger` in the fork's library and the `__dg_` names in generated code
  all carry it.
- [ ] **Check the crate names** `danger-rt` and `dangerc` on crates.io before publishing any crate.

## Before a bundled release

- [ ] **Make the repositories public, or not.** `JackDanger/danger` and `JackDanger/danger-rattle`
  are private. `install.sh` downloads from
  `https://github.com/JackDanger/danger/releases/download/v{version}/{file}`, which serves nothing
  while the repository is private or has no release; `DANGER_RELEASE_URL` overrides it.
- [ ] **Remove the infrastructure details that remain.** `danger`, the scripts, the README and
  the tutorial name no host and no host path: they read `DANGER_BUILD_HOST`, `DANGER_FORK_ROOT`
  and the like from the environment. `AGENTS.md` (and `CLAUDE.md`, its link) still gives the
  private build host's values, and so do the internal documents `docs/rattle-fork.md`,
  `docs/explorer.md`, `docs/gzippy-port.md` and `docs/llvm-backend.md`. Decide whether they stay
  in a public copy.
- [ ] **Review the history.** Commit messages and older versions of every file are public with the
  repository. Decide whether to publish the history or a fresh one.
- [ ] **Set the version** in `install.sh` (`version=`) and pass the same one to `release.sh`.
- [ ] **Drop `install.sh`'s `--go-ahead` gate** at the first public release, so that users run it
  plainly. `release.sh` keeps its own.
- [ ] **Decide the AArch64 story.** [aarch64-host.md](aarch64-host.md) builds the fork's compiler
  for AArch64 through mir-llvm, and `release.sh` puts it in the AArch64 archive with the library
  and `danger-fork`. It is unbuilt, and it waits on mir-llvm work that the page lists: foreign
  calls through the shims, a hosted runtime, and the legacy system calls. `release.sh
  --no-aarch64-rattle` makes the reduced AArch64 archive, which checks programs and builds them
  with rustc. Decide:
  - whether the first release waits for the AArch64 compiler or ships without it;
  - whether a compiler that mir-llvm and LLVM compiled, not Rattle's own back end, may check
    verdicts, so that the AArch64 archive could hold proof kits;
  - whether a verdict, proved against Rattle's x86-64 machine, covers an AArch64 build of the
    same MIR, given AArch64's weaker memory model. Until both are decided, verdicts stay
    x86-64-only.
- [ ] **Decide what a release promises.** The README's status table marks the prototype, the
  fork, verdicts and the grammar. Decide whether a first release says "research preview", and
  whether it ships the prototype, the fork, or both.
- [ ] **Sign the archives, or not.** `release.sh` writes `SHA256SUMS`, which `install.sh` checks.
  That guards against a damaged download, not a replaced one, since both come from the same
  place. A signature (for example with `minisign` or Sigstore) would cover that.
- [ ] **Run `release.sh`** with `--go-ahead` on the host that holds the fork's trusted build and its
  proof kits, then attach the two archives and `SHA256SUMS` to a release.

## Announcing

- [ ] **Decide when, where and to whom**, after everything above.
