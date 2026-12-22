#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/aarch64-rattle.sh --rattle COMPILER --sources RATTLE_DIR --mir-llvm DIR --output DIR

Builds the fork's compiler for AArch64 Linux, as docs/aarch64-host.md describes, and writes it to
DIR/rattle, a static aarch64-unknown-linux-musl executable. It runs on an x86-64 host with the
fork's trusted checkout:
  1. COMPILER, the x86-64 rattle, writes the MIR of every crate below compiler/cli/rattle, in the
     bootstrap's order, and antt.shims for compiler/antt.
  2. DIR's mir-llvm, built, emits the whole compiler for AArch64 with --hosted and --shims, and
     clang-19 compiles it with the hosted runtime into one relocatable object, rattle.imports.
  3. Cargo builds the fork's bootstrap/image for aarch64-unknown-linux-musl around that object.
RATTLE_DIR is the checkout's rattle/ folder, after a bootstrap has written its generated crates
under build/. The script writes nothing there: its Cargo workspace and target are under DIR.
mir-llvm needs --hosted and --shims, which docs/aarch64-host.md specifies; until it has them the
script stops before step 1 and says so. A function that mir-llvm would stub fails the build.
  MIR_LLVM_TOOL  the mir-llvm executable (default DIR/target/release/mir-llvm)
  CLANG   the clang that compiles the IR (default clang-19)
  LLD     the linker that joins the objects (default ld.lld)"

rattle= sources= mir_llvm= output=
while [ $# -gt 0 ]; do
  case $1 in
    --rattle|--sources|--mir-llvm|--output)
      [ $# -ge 2 ] || { echo "error: $1 takes a path" >&2; exit 2; }
      case $1 in
        --rattle) rattle=$(realpath "$2") ;;
        --sources) sources=$(realpath "$2") ;;
        --mir-llvm) mir_llvm=$(realpath "$2") ;;
        --output) output=$(realpath -m "$2") ;;
      esac
      shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "error: unknown option \`$1\`" >&2; echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$mir_llvm" ] && [ -n "$output" ] || { echo "$usage" >&2; exit 2; }

fail() { echo "aarch64-rattle.sh: $*" >&2; exit 1; }
clang=${CLANG:-clang-19}
lld=${LLD:-ld.lld}
tool=${MIR_LLVM_TOOL:-$mir_llvm/target/release/mir-llvm}
[ "$(uname -m)" = x86_64 ] || fail "runs on x86-64, where the fork's compiler writes the MIR"
[ -x "$rattle" ] || fail "no compiler at $rattle"
[ -f "$sources/bootstrap/steps.sh" ] || fail "$sources is not the fork's rattle/ folder"
[ -f "$sources/build/compiler/cli/source-hash/src/lib.rt" ] \
  || fail "$sources has no generated crates under build/; run its bootstrap first, so the AArch64 compiler has the same source hash as COMPILER"
[ -x "$tool" ] || fail "no mir-llvm at $tool; build it with cargo build --release"
for tool_name in "$clang" "$lld" cargo rustup; do
  command -v "$tool_name" > /dev/null || fail "needs $tool_name on PATH"
done
rustup target list --installed | grep -qx aarch64-unknown-linux-musl \
  || fail "cargo cannot build the image for AArch64: run \`rustup target add aarch64-unknown-linux-musl\` in the toolchain that $sources/../antt chooses"
help=$("$tool" 2>&1 || true)
for option in --hosted --shims; do
  grep -q -- "$option" <<< "$help" || fail "mir-llvm has no $option yet; docs/aarch64-host.md, \"What mir-llvm lacks\", says what it must do"
done
[ -f "$mir_llvm/runtime/hosted.c" ] || fail "mir-llvm has no runtime/hosted.c yet; docs/aarch64-host.md says what it must do"

triple=aarch64-unknown-linux-gnu
musl=aarch64-unknown-linux-musl
mir=$output/mir
mkdir -p "$mir" "$output/object" "$output/image"

echo "aarch64-rattle.sh: the MIR of the compiler's crates" >&2
crate_list=$(
  builtin cd "$sources"
  source bootstrap/steps.sh
  crates compiler/cli/rattle
)
(
  builtin cd "$sources"
  source bootstrap/steps.sh
  for crate in $crate_list; do
    options=()
    for dependency in $(dependencies "$crate"); do
      dependency=$mir/$(name "$dependency")
      options+=(--interface "$dependency.interface" --codegen-interface "$dependency.codegen-interface")
    done
    echo "  $(name "$crate")" >&2
    step "$rattle" "$mir" "$crate" interface "${options[@]}" "$(root "$crate")"
    step "$rattle" "$mir" "$crate" codegen-interface "${options[@]}" "$(root "$crate")"
    step "$rattle" "$mir" "$crate" mir "${options[@]}" "$(root "$crate")"
  done
  options=()
  for dependency in $(dependencies compiler/antt); do
    dependency=$mir/$(name "$dependency")
    options+=(--interface "$dependency.interface" --codegen-interface "$dependency.codegen-interface")
  done
  step "$rattle" "$mir" compiler/antt shims "${options[@]}" "$(root compiler/antt)"
)
mirs=()
for crate in $crate_list; do
  mirs+=("$mir/${crate##*[/:]}.mir")
done
[ -s "$mir/antt.shims" ] || fail "rattle shims wrote no $mir/antt.shims"

echo "aarch64-rattle.sh: the compiler through mir-llvm and $clang" >&2
object=$output/object
"$tool" emit --crate rattle --target aarch64 --hosted --shims "$mir/antt.shims" --output "$object/rattle.ll" "${mirs[@]}" \
  2> "$object/emit.log" || { cat "$object/emit.log" >&2; fail "mir-llvm could not emit the compiler"; }
if grep -q '^unsupported: ' "$object/emit.log"; then
  grep '^unsupported: ' "$object/emit.log" | sort | uniq -c | sort -rn | head -40 >&2
  fail "mir-llvm stubbed out functions of the compiler; docs/aarch64-host.md lists what it lacks"
fi
machine=(--target=$triple -march=armv8-a -moutline-atomics -fPIC)
"$clang" "${machine[@]}" -O3 -c "$object/rattle.ll" -o "$object/rattle.o"
"$clang" "${machine[@]}" -O2 -fno-stack-protector -c "$mir_llvm/runtime/hosted.c" -o "$object/hosted.o"
"$lld" -r "$object/rattle.o" "$object/hosted.o" -o "$object/rattle.imports"

echo "aarch64-rattle.sh: the image for $musl" >&2
fork=$(dirname "$sources")
workspace=$output/image
install -m 644 "$sources"/bootstrap/image/Cargo.toml "$sources"/bootstrap/image/*.rs "$fork/antt/Cargo.lock" "$workspace/"
[ ! -d "$sources/bootstrap/image/allocator" ] || cp -R -- "$sources/bootstrap/image/allocator" "$workspace/"
[ ! -d "$sources/bootstrap/image/memory" ] || cp -R -- "$sources/bootstrap/image/memory" "$workspace/"
ln -sfn "$fork/antt" "$workspace/antt"
ln -sfn "$sources/compiler/antt-facade" "$workspace/facade"
install -m 644 "$mir/antt.shims" "$object/rattle.imports" "$workspace/"
rustflags=$(grep -o -- '-C[^"]*' "$sources/bazel/rust.bzl" | xargs)
env -C "$fork/antt" LC_ALL=C RUSTFLAGS="$rustflags" RUSTC_WRAPPER="$sources/bootstrap/for-musl.sh" \
  cargo rustc --release --offline --target $musl --target-dir "$output/cargo" \
  --manifest-path "$workspace/Cargo.toml" --bin image -- "-Lnative=$workspace" -Clink-arg=--build-id=sha1
built=$output/cargo/$musl/release/image
[ -f "$built" ] && [ ! -L "$built" ] || fail "cargo wrote no image at $built"
install -m 755 "$built" "$output/rattle.partial"
mv -- "$output/rattle.partial" "$output/rattle"
echo "$output/rattle"
