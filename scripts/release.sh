#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/release.sh --go-ahead --version VERSION [--output DIR] [--no-smoke]

Do not run this without the project owner's go-ahead. It makes release archives; it uploads,
tags and publishes nothing, and --go-ahead says that you have that go-ahead.

Builds, for each target, danger-VERSION-TARGET.tar.gz in DIR (default target/release/VERSION),
and DIR/SHA256SUMS with the SHA-256 of each archive. The targets are x86_64-unknown-linux-gnu
and aarch64-unknown-linux-gnu. Each archive unpacks to danger-VERSION/:
  bin/danger                        the danger CLI, built with cargo for the target
  lib/danger/crates/danger-rt       the runtime and model checker that every \`danger check\` compiles
  lib/danger/examples               the examples
  lib/danger/toolchain/mir-llvm     the fork's tools/mir-llvm: its binary for the target, compile.sh,
                                    library.sh, and the runtime it links into every LLVM build
  share/doc/danger                  the README, the tutorial, and the fork's LICENSE and notices
The x86-64 archive also holds the fork's toolchain, so that a user skips the bootstrap and Bazel:
  bin/danger-fork                   scripts/fork.sh, the fork path
  lib/danger/toolchain/bin/rattle   the trusted compiler of the proof kits below
  lib/danger/toolchain/proofs       the kits current and current-release, as
                                    scripts/rattle-proof-kit.sh made them
  lib/danger/toolchain/mir          the standard library in debug and release modes, as
                                    tools/mir-llvm/library.sh writes it, under the compiler's hash
  lib/danger/toolchain/scripts      rattle-build.sh and rattle-verdict.sh
The fork's compiler is built by Rattle's own back end, which emits x86-64 Linux only, so the
AArch64 archive has no rattle, no kits and no library: there \`danger\` checks programs and builds
them with rustc. An x86-64 host still builds AArch64 programs with \`danger build --backend llvm
--target aarch64\`.

Run it where the fork's trusted build and its proof kits are. Before it packs anything it checks
that both kits hold the same compiler, that the compiler has the model lowering and the explorer,
and that Bazel's library is the one the debug kit proved. Unless --no-smoke, it then unpacks the
x86-64 archive and checks that \`danger check\` fails examples/peterson.dg with the variant bug
and passes it without, and that \`danger build --backend rattle-o3 --release\` proves and builds it.
  DANGER_FORK_ROOT    where the defaults below are (default ~/danger-fork)
  RATTLE_PROOFS_ROOT  where the kits are (default DANGER_FORK_ROOT/proofs)
  RATTLE_SOURCES      the fork's rattle/ directory, for tools/mir-llvm, the library's sources and
                      the notices (default DANGER_FORK_ROOT/rattle/rattle)
  RATTLE_LIBRARY      the standard library that Bazel proved (default RATTLE_SOURCES/bazel-bin/library)
  AARCH64_LINKER      the linker cargo uses for AArch64 (default aarch64-linux-gnu-gcc)
  SOURCE_DATE_EPOCH   the time stamped on every file in the archives (default: the last commit's)"

go_ahead= version= output= smoke=1
while [ $# -gt 0 ]; do
  case $1 in
    --go-ahead) go_ahead=1; shift ;;
    --version) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; version=$2; shift 2 ;;
    --output) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; output=$2; shift 2 ;;
    --no-smoke) smoke=; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "error: unknown option \`$1\`" >&2; echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$go_ahead" ] || { echo "error: release.sh runs only with the project owner's go-ahead; pass --go-ahead once you have it" >&2; exit 2; }
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?$ ]] || { echo "error: --version takes a version such as 0.1.0, not \`$version\`" >&2; exit 2; }

fail() { echo "release.sh: $*" >&2; exit 1; }
for tool in cargo rustup sha256sum tar gzip; do
  command -v "$tool" > /dev/null || fail "needs $tool on PATH"
done

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
proofs=${RATTLE_PROOFS_ROOT:-$fork_root/proofs}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
bazel_library=${RATTLE_LIBRARY:-$sources/bazel-bin/library}
aarch64_linker=${AARCH64_LINKER:-aarch64-linux-gnu-gcc}
output=$(realpath -m "${output:-$root/target/release/$version}")
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-$(git -C "$root" log -1 --format=%ct)}
targets=(x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu)
crates=(core os access heap global alloc std)

[ -z "$(git -C "$root" status --porcelain -- crates scripts examples Cargo.toml Cargo.lock)" ] \
  || fail "the Danger checkout has uncommitted changes under crates, scripts or examples; a release is built from a commit"
debug_kit=$(realpath "$proofs/current") release_kit=$(realpath "$proofs/current-release")
for kit in "$debug_kit" "$release_kit"; do
  [ -s "$kit/linux_logic.list" ] && [ -x "$kit/rattle" ] || fail "no proof kit at $kit; make one with scripts/rattle-proof-kit.sh"
done
cmp -s "$debug_kit/rattle" "$release_kit/rattle" \
  || fail "the kits current and current-release hold different compilers; make both from one bootstrap"
rattle=$debug_kit/rattle
help=$("$rattle" --help 2>&1 || true)
for option in --danger-model --explore; do
  grep -q -- "$option" <<< "$help" || fail "the kits' compiler has no $option, so it predates the fork path; make the kits from a bootstrap of the fork's danger branch"
done
for crate in "${crates[@]}"; do
  for kind in rti rtc rtb; do
    cmp -s "$bazel_library/$crate/$crate.$kind" "$debug_kit/library/$crate/$crate.$kind" \
      || fail "Bazel's $crate.$kind in $bazel_library is not the one the kit $(basename "$debug_kit") proved; rebuild //library/... in debug mode with the kit's compiler"
  done
done
[ -f "$sources/tools/mir-llvm/Cargo.toml" ] || fail "no tools/mir-llvm in $sources"
rustup target list --installed | grep -qx aarch64-unknown-linux-gnu \
  || fail "cargo cannot build for AArch64 here: run \`rustup target add aarch64-unknown-linux-gnu\`"
command -v "$aarch64_linker" > /dev/null || fail "needs $aarch64_linker to link AArch64 binaries; install gcc-aarch64-linux-gnu or set AARCH64_LINKER"

work=$(mktemp -d "${TMPDIR:-/tmp}/danger-release.XXXXXX")
cleanup() {
  find "$work" -type d -exec chmod u+w {} + 2> /dev/null || true
  find "$work" -mindepth 1 \( -type f -o -type l \) -delete
  find "$work" -depth -type d -empty -delete
}
trap cleanup EXIT
mkdir -p "$output"

hash=$(sha256sum < "$rattle" | cut -c1-16)
library=$work/library
mkdir -p "$library"
for mode in debug release; do
  echo "release.sh: the standard library in $mode mode" >&2
  "$sources/tools/mir-llvm/library.sh" --rattle "$rattle" --sources "$sources" --library "$bazel_library" \
    --mode "$mode" --output "$library/$mode"
done

export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=$aarch64_linker
for target in "${targets[@]}"; do
  echo "release.sh: danger and mir-llvm for $target" >&2
  cargo build --quiet --release --locked --target "$target" --manifest-path "$root/Cargo.toml" -p dangerc \
    --target-dir "$work/cargo/danger"
  cargo build --quiet --release --locked --target "$target" --manifest-path "$sources/tools/mir-llvm/Cargo.toml" \
    --target-dir "$work/cargo/mir-llvm"
done

notices() {
  local into=$1 fork
  fork=$(dirname "$sources")
  mkdir -p "$into/rattle"
  cp -- "$fork/LICENSE" "$fork/NOTICE" "$into/rattle/"
  cp -- "$sources/NOTICE" "$into/rattle/NOTICE.rattle"
  env -C "$fork" find . -path '*/third_party/*' -type f \
    \( -iname 'LICENSE*' -o -iname 'NOTICE*' -o -iname 'COPYING*' -o -iname 'COPYRIGHT*' \) -print0 \
    | while IFS= read -r -d '' file; do
        mkdir -p "$into/rattle/$(dirname "$file")"
        cp -- "$fork/$file" "$into/rattle/$file"
      done
  for notice in antt/NOTICE.md antt/mathlib/NOTICE.md; do
    [ ! -f "$fork/$notice" ] || { mkdir -p "$into/rattle/$(dirname "$notice")"; cp -- "$fork/$notice" "$into/rattle/$notice"; }
  done
}

package() {
  local target=$1 name=danger-$version stage
  stage=$work/stage/$target/$name
  local lib=$stage/lib/danger toolchain=$stage/lib/danger/toolchain
  mkdir -p "$stage/bin" "$lib/crates" "$toolchain/mir-llvm/target/release" "$stage/share/doc/danger/docs"
  cp -- "$work/cargo/danger/$target/release/danger" "$stage/bin/danger"
  mkdir -p "$lib/crates/danger-rt"
  cp -- "$root/crates/danger-rt/Cargo.toml" "$lib/crates/danger-rt/"
  cp -R -- "$root/crates/danger-rt/src" "$lib/crates/danger-rt/src"
  sed -i -e 's/^edition\.workspace = true$/edition = "2021"/' -e '/^license\.workspace = true$/d' "$lib/crates/danger-rt/Cargo.toml"
  printf '[workspace]\nresolver = "2"\nmembers = ["crates/danger-rt"]\n' > "$lib/Cargo.toml"
  cp -R -- "$root/examples" "$lib/examples"

  local mir_llvm=$sources/tools/mir-llvm
  cp -- "$mir_llvm/compile.sh" "$mir_llvm/library.sh" "$toolchain/mir-llvm/"
  cp -R -- "$mir_llvm/runtime" "$toolchain/mir-llvm/runtime"
  cp -- "$work/cargo/mir-llvm/$target/release/mir-llvm" "$toolchain/mir-llvm/target/release/mir-llvm"

  if [ "$target" = x86_64-unknown-linux-gnu ]; then
    mkdir -p "$toolchain/bin" "$toolchain/proofs" "$toolchain/mir/$hash" "$toolchain/scripts"
    cp -RL -- "$debug_kit" "$toolchain/proofs/current"
    cp -RL -- "$release_kit" "$toolchain/proofs/current-release"
    find "$toolchain/proofs" -type d -exec chmod u+w {} +
    ln -f -- "$toolchain/proofs/current/rattle" "$toolchain/proofs/current-release/rattle"
    ln -s ../proofs/current/rattle "$toolchain/bin/rattle"
    cp -R -- "$library/debug" "$toolchain/mir/$hash/debug"
    cp -R -- "$library/release" "$toolchain/mir/$hash/release"
    cp -- "$root/scripts/rattle-build.sh" "$root/scripts/rattle-verdict.sh" "$toolchain/scripts/"
    cp -- "$root/scripts/fork.sh" "$stage/bin/danger-fork"
    chmod 755 "$stage/bin/danger-fork"
  fi

  cp -- "$root/README.md" "$stage/share/doc/danger/"
  cp -- "$root/docs/tutorial.md" "$root/docs/power.md" "$stage/share/doc/danger/docs/"
  notices "$stage/share/doc/danger"
  printf 'danger %s %s\ncommit %s\nrattle %s\nkit current %s\nkit current-release %s\n' "$version" "$target" \
    "$(git -C "$root" rev-parse HEAD)" "$(sha256sum < "$rattle" | cut -d' ' -f1)" \
    "$(basename "$debug_kit")" "$(basename "$release_kit")" > "$stage/share/doc/danger/BUILD-INFO"
  if [ "$target" = aarch64-unknown-linux-gnu ]; then
    printf 'kit none: the fork compiler runs on x86-64 only\n' >> "$stage/share/doc/danger/BUILD-INFO"
  fi

  local archive=$output/$name-$target.tar.gz
  tar -C "$work/stage/$target" --sort=name --owner=0 --group=0 --numeric-owner --mtime="@$SOURCE_DATE_EPOCH" \
    -cf - "$name" | gzip -n -9 > "$archive.partial"
  mv -- "$archive.partial" "$archive"
  echo "release.sh: $archive" >&2
}

for target in "${targets[@]}"; do package "$target"; done
env -C "$output" sha256sum -- "danger-$version-${targets[0]}.tar.gz" "danger-$version-${targets[1]}.tar.gz" > "$output/SHA256SUMS.partial"
mv -- "$output/SHA256SUMS.partial" "$output/SHA256SUMS"

if [ -n "$smoke" ]; then
  echo "release.sh: smoke test of the x86-64 archive" >&2
  trial=$work/trial
  mkdir -p "$trial"
  tar -C "$trial" -xzf "$output/danger-$version-x86_64-unknown-linux-gnu.tar.gz"
  danger=$trial/danger-$version/bin/danger
  example=$trial/danger-$version/lib/danger/examples/peterson.dg
  export DANGER_TARGET_DIR=$trial/cache
  unset DANGER_HOME DANGER_TOOLCHAIN DANGER_BUILD_HOST
  if "$danger" check "$example" --variant bug > "$trial/bug.log" 2>&1; then
    fail "the unpacked danger passed peterson.dg with the variant bug; see $trial/bug.log"
  fi
  grep -q '^INVARIANT VIOLATED: `mutual_exclusion`' "$trial/bug.log" || { cat "$trial/bug.log" >&2; fail "peterson.dg with bug did not violate mutual_exclusion"; }
  "$danger" check "$example" > "$trial/pass.log" 2>&1 || { cat "$trial/pass.log" >&2; fail "the unpacked danger did not pass peterson.dg"; }
  built=$("$danger" build "$example" --backend rattle-o3 --release 2> "$trial/build.log") || { cat "$trial/build.log" >&2; fail "the unpacked toolchain could not prove and build peterson.dg"; }
  [ -x "$built" ] || fail "danger build printed $built, which is not an executable"
  echo "release.sh: the x86-64 archive checks, fails and passes peterson.dg, and proves and builds it" >&2
fi
cat "$output/SHA256SUMS"
