# Publishing Danger

Danger releases consist of **two coordinated sets of artifacts**:

1. **CLI archives** (`danger-VERSION-TARGET.tar.gz` + `SHA256SUMS`) built and published by [`.github/workflows/release.yml`](../.github/workflows/release.yml).
2. **Prebuilt Rattle + `mir-llvm` toolchain archives** (`danger-rattle-VERSION-TARGET.tar.gz`, per-archive `.sha256`, and `TOOLCHAIN_SHA256SUMS`) built and verified by [`.github/workflows/release-toolchain.yml`](../.github/workflows/release-toolchain.yml) using [`scripts/package-rattle-toolchain.sh`](../scripts/package-rattle-toolchain.sh).

For end-user installation instructions, see [Install Danger](installation.md).

## Platform Support Matrix

| Target Triple | CLI Archive (`release.yml`) | Rattle + `mir-llvm` Toolchain (`release-toolchain.yml`) | Notes |
|---|---|---|---|
| `x86_64-unknown-linux-gnu` | Automated + smoke-tested | Automated + `toolchain install` smoke-tested | Primary proof/build target; supports full bootstrap (`bootstrap.sh`) and trusted proof kits (`scripts/release.sh`) |
| `aarch64-unknown-linux-gnu` | Automated + smoke-tested | Automated + `toolchain install` smoke-tested | Linked by the same run's x86-64 compiler, then has to make itself again byte for byte (`dev/aarch64-native.sh --linked`); model verdicts transport: [aarch64-verdicts.sh](../scripts/aarch64-verdicts.sh) pins the lowered MIR byte for byte against the x86-64 kit compiler, and BUILD-INFO in the CLI archive carries the sound-interim (FormalInduction.antt's chain mod) |
| `aarch64-apple-darwin` | Automated + smoke-tested | Automated + `toolchain install` smoke-tested | Linked by the same run's x86-64 compiler, then has to make itself again byte for byte (`dev/aarch64-native.sh --linked`) (installs Homebrew `bash`/GNU tools on CI) |
| `x86_64-apple-darwin` | Automated + smoke-tested | Not yet supported | Rattle (`--target x86_64-linux\|aarch64-linux\|arm64-macos`) and `mir-llvm` have no Darwin x86-64 backend yet |
| `x86_64-pc-windows-msvc` | Automated + PowerShell smoke-tested | Not yet supported | Uses `rustc` fallback backend today; Rattle/`mir-llvm` toolchain archives are POSIX-only |

## Release Checklist

### 1. Prepare and verify `main`
- Ensure `cargo clippy --all-targets -- -D warnings` and `cargo test -p dangerc --bin danger` are green on `main`.
- Ensure the intended version bump PR updates `version=` in `install.sh` and `-Version` in `install.ps1` (keeping the previous pinned `SHA256SUMS` guard intact for older `--version` installs).

- Run every soundness check on the commit to release, and wait for it to pass. No release is made of a commit without that, or of one where any run failed: both workflows and `scripts/release.sh` ask [`scripts/require-soundness.sh`](../scripts/require-soundness.sh).
  ```sh
  gh workflow run soundness.yml --ref main
  bash scripts/require-soundness.sh "$(git rev-parse origin/main)"
  ```
  For a commit that `main` has moved past, push the tag, run the checks with `--ref vX.Y.Z`, and then run the failed release run again.

### 2. Cut the release (one command)
Push a version tag (or run `release.yml` via `workflow_dispatch`):
```sh
git tag vX.Y.Z && git push origin vX.Y.Z
```
That single push automatically:
1. Builds, smoke-tests, and publishes all **5 CLI archives** + `SHA256SUMS` to `vX.Y.Z`.
2. Chains [`release-toolchain.yml`](../.github/workflows/release-toolchain.yml) with `seed_release: auto`, so that the latest prior release's x86-64 Linux compiler builds the new one, which links the ARM64 compilers, to build and smoke-test all **3 supported Rattle + `mir-llvm` toolchains**, and attach them + `TOOLCHAIN_SHA256SUMS` to `vX.Y.Z`.

Verify that `vX.Y.Z` contains:
- `danger-X.Y.Z-x86_64-unknown-linux-gnu.tar.gz`
- `danger-X.Y.Z-aarch64-unknown-linux-gnu.tar.gz`
- `danger-X.Y.Z-aarch64-apple-darwin.tar.gz`
- `danger-X.Y.Z-x86_64-apple-darwin.tar.gz`
- `danger-X.Y.Z-x86_64-pc-windows-msvc.tar.gz`
- `SHA256SUMS`
- `danger-rattle-X.Y.Z-x86_64-unknown-linux-gnu.tar.gz` (+ `.sha256`)
- `danger-rattle-X.Y.Z-aarch64-unknown-linux-gnu.tar.gz` (+ `.sha256`)
- `danger-rattle-X.Y.Z-aarch64-apple-darwin.tar.gz` (+ `.sha256`)
- `TOOLCHAIN_SHA256SUMS`

### 3. Re-run toolchains alone (optional)
If you only need to rebuild or re-attach toolchains for an existing release:
```sh
gh workflow run release-toolchain.yml --ref main \
  -f version=X.Y.Z \
  -f attach_to_release=true \
  -f seed_release=auto
```

> Note: `x86_64-apple-darwin` and `x86_64-pc-windows-msvc` ship CLI archives via `release.yml`, but do not yet have native Rattle/`mir-llvm` toolchain archives.

Each job runs `danger toolchain install --archive ...` and `danger doctor --backend llvm` before uploading.

> **Manual fallback:** On a dedicated build host with a prebuilt `rattle` and `mir-llvm`, package and verify directly:
> ```sh
> bash scripts/package-rattle-toolchain.sh \
>   --version X.Y.Z \
>   --rattle /path/to/rattle \
>   --rattle-sources rattle/rattle \
>   --mir-llvm rattle/rattle/tools/mir-llvm \
>   --target "$(rustc -vV | sed -n 's/^host: //p')" \
>   --output dist/
> gh release upload vX.Y.Z dist/danger-rattle-X.Y.Z-*.tar.gz dist/danger-rattle-X.Y.Z-*.tar.gz.sha256
> ```

If `publish` ends in `HTTP 403: Resource not accessible by integration`, all five archives have passed.
Publish those same files from your own login, and then start the toolchains on the tag:

```bash
gh run download RUN_ID -D parts
mkdir assets
find parts -name 'danger-*.tar.gz' -exec cp {} assets/ \;
env -C assets sh -c 'sha256sum danger-*.tar.gz > SHA256SUMS'
gh release create vX.Y.Z --verify-tag --title "Danger X.Y.Z" --notes-file NOTES.md assets/*
gh workflow run release-toolchain.yml --ref vX.Y.Z -f version=X.Y.Z
```

### 4. Pin `SHA256SUMS` and update Homebrew
1. Download `SHA256SUMS` and `TOOLCHAIN_SHA256SUMS` from `vX.Y.Z` and verify every archive locally with `sha256sum -c` (or `shasum -a 256 -c`).
2. Pin the SHA-256 of the published `SHA256SUMS` file in both `install.sh` and `install.ps1`.
3. Test a fresh installation (`danger demo`, `danger doctor --backend llvm`, and `danger toolchain install --version X.Y.Z`).
4. Run [`.github/workflows/homebrew.yml`](../.github/workflows/homebrew.yml) to test and update the Homebrew tap.

## Trusted Proof-Kit / Bundled Releases (`scripts/release.sh`)

`scripts/release.sh` is a separate, local release script for hosts holding a trusted bootstrap build and verified x86-64 proof kits (`current` and `current-release`). It still requires `--go-ahead` and does not upload, tag, or publish anything.

## Verdicts on the AArch64 artifacts (decided)

An AArch64 artifact (CLI archive with a native `bin/rattle`, or a `danger-rattle` toolchain
archive) carries the fork's compiler, whose checking MIR the
[aarch64-verdicts.sh](../scripts/aarch64-verdicts.sh) fixture pins byte for byte against the
x86-64 kit compiler's on the same sources: both `rattle mir` outputs equal per model once each
model's own compiler-identity header is excluded. The checker is a pure function of the MIR
and the knob set (FormalInduction.antt's chain mod states the lemma-chain instantiation; the
induction chain takes each lemma as an assumption at both ends), so a PASS/FAIL/INCOMPLETE
verdict a user gets on the AArch64 host is the verdict the x86-64 kit's compiler writes.

Standing caveats (the sound-interim):
- The proof kits still pin the x86-64 kit compiler: Bazel's library proofs, and
  `rattle-verdict.sh --target aarch64`'s guarded syscall conversions, run there.
- The fixture's verdict-channel comparison rides the archive's own `bin/rattle` and the
  archive-side standard-library interface sets; on a host that does not have them, the
  fixture exits nonzero rather than passing silently.

The fixture's standing run, recorded: on the aarch64 laptop with the x86-64 kit compiler
under `RUN_UNDER=qemu-x86_64-static` (`scripts/aarch64-verdicts.sh --preemptions 2`), both
sides agree on every channel for all five entries — `INVARIANT VIOLATED: \`mutual_exclusion\``
for peterson.dg+bug, and for the other four the same bound-reached INCOMPLETE with identical
state, transition and statement counts. The two bounded explorers start directly under the
pin: the fixture's models loop rather than return, so a plain `interpret` run never ends and
never prints an option suggestion to learn from. The host's limit command stays outside the
guest runner — the limit binary is of the host's own architecture, and starting it under the
runner dies silently with no output.

## Licensing & Attribution Checklist (Redistribution)

When redistributing prebuilt Rattle + `mir-llvm` toolchain archives under Apache 2.0:
- Carry `LICENSE`, `NOTICE`, `rattle/NOTICE`, `antt/NOTICE.md`, `antt/mathlib/NOTICE.md`, and every third-party license/notice file under `share/doc/danger-rattle/` (automated by `scripts/package-rattle-toolchain.sh`).
- Ensure modified Rattle files carry modification notices per Apache 2.0 §4(b).
- Keep vendored runtime notices under `mir-llvm/runtime/` (musl MIT `COPYRIGHT`, LLVM compiler-rt/libunwind Apache 2.0 with LLVM exceptions).
