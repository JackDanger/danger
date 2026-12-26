#!/usr/bin/env bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
shopt -s inherit_errexit

usage() {
  cat << 'EOF2'
usage: dev/aarch64-native.sh [--library DIR] COMPILER
       dev/aarch64-native.sh --link-for TARGET COMPILER
       dev/aarch64-native.sh --linked DIR

Builds a native AArch64 Linux compiler from this checkout, as build/aarch64/rattle, with
build/aarch64/libantt_facade.so beside it. It runs on an AArch64 Linux machine.

COMPILER is a trusted compiler that can emit aarch64-linux code: an AArch64 build of this script's
own output, or an x86-64 compiler (such as a prebuilt toolchain's bin/rattle) run under
qemu-x86_64 by a wrapper script.

1. COMPILER writes every crate's interfaces and aarch64-linux MIR, below compiler/cli/rattle, one
   depth of the crate graph at a time, and antt.shims for compiler/antt.
2. Cargo builds antt, its facade and those shims natively as libantt_facade.so: the image of the
   x86-64 bootstrap, as a shared library that libc loads.
3. COMPILER's ARM64 back end links the MIR into a dynamic-PIE ELF that binds the shims from
   libantt_facade.so, found through DT_RUNPATH $ORIGIN, or on macOS from @loader_path/libantt_facade.dylib.

With --link-for, COMPILER is a compiler of this checkout for any machine, and the script does only
steps 1 and 3, for TARGET (aarch64-linux or arm64-macos). It writes build/aarch64-TARGET/rattle and
antt.shims. An x86-64 compiler takes a few minutes, and needs no older ARM64 compiler.

With --linked, DIR holds those two files, and this AArch64 machine does step 2. Then the new compiler
does steps 1 and 3 itself, and the script fails unless it writes the same compiler again.

With --library, COMPILER is older than this checkout's library, which it cannot compile (a newer
lang item, intrinsic or coherence rule), and DIR is COMPILER's own library: a prebuilt toolchain's
rattle/library. As dev/seed.sh does on x86-64, the script first builds this checkout's compiler
over DIR in a scratch worktree, build/aarch64-seed/tree, and then builds this checkout with that
native compiler. From an x86-64 toolchain archive, under qemu, the two stages took 20 and 33
minutes on 8 AArch64 cores.

As with dev/fastloop.sh, a step runs again only when its inputs or COMPILER change, and nothing
checks what it makes: it is a dev compiler that no theorem covers.
JOBS caps how many steps run at once; it defaults to the number of processors.
EOF2
}

case ${1:-} in -h | --help) usage; exit 0 ;; esac
library=
link_for=
linked=
case ${1:-} in
  --library)
    [ $# -ge 2 ] || { usage >&2; exit 2; }
    library=$(realpath "$2")
    shift 2
    ;;
  --link-for)
    [ $# -ge 2 ] || { usage >&2; exit 2; }
    link_for=$2
    shift 2
    ;;
  --linked)
    [ $# -eq 2 ] || { usage >&2; exit 2; }
    linked=$(realpath "$2")
    set -- "$linked/rattle"
    ;;
esac
[ $# -eq 1 ] || { usage >&2; exit 2; }
given=$(realpath "$1")
script=$(realpath "$0")
cd "$(dirname "$0")/.."

if [ -n "$library" ]; then
  [ -f "$library/core/src/lib.rt" ] || { echo "error: $library has no core/src/lib.rt" >&2; exit 2; }
  tree=$PWD/build/aarch64-seed/tree
  [ -d "$tree" ] || git worktree add --detach "$tree" HEAD
  git -C "$tree" checkout --quiet --force --detach "$(git rev-parse HEAD)"
  seeded=$tree/${PWD#"$(git rev-parse --show-toplevel)"/}
  rm -rf "$seeded/library"
  cp -R "$library" "$seeded/library"
  # A toolchain's library has only sources; the crate graph is read from the build files.
  for crate in library/*/; do
    [ ! -d "$seeded/$crate" ] || [ -f "$seeded/$crate/BUILD.bazel" ] || install -m 644 "$crate/BUILD.bazel" "$seeded/$crate"
  done
  install -m 755 "$script" "$seeded/dev/aarch64-native.sh"
  for built in build/cargo/release/antt build/mounts; do
    [ ! -e "$built" ] || [ -e "$seeded/$built" ] || { mkdir -p "$seeded/$(dirname "$built")"; cp -R "$built" "$seeded/$built"; }
  done
  echo "Stage 1: this checkout's compiler over $library"
  bash "$seeded/dev/aarch64-native.sh" "$given"
  mkdir -p build/aarch64-seed/compiler
  install -m 755 "$seeded"/build/aarch64/{rattle,libantt_facade.*} build/aarch64-seed/compiler/
  echo "Stage 2: this checkout with that compiler"
  exec bash "$script" "$PWD/build/aarch64-seed/compiler/rattle"
fi
source bootstrap/steps.sh
# steps.sh sets these up for the x86-64 musl image; this script builds natively.
unset RUSTFLAGS RUSTC_WRAPPER

host_os_arch="$(uname -s)-$(uname -m)"
case "${link_for:-$host_os_arch}" in
  Linux-aarch64 | aarch64-linux)
    rattle_target=aarch64-linux
    facade_lib=libantt_facade.so
    image=$facade_lib
    ;;
  Darwin-arm64 | arm64-macos)
    rattle_target=arm64-macos
    facade_lib=libantt_facade.dylib
    image=@loader_path/$facade_lib
    ;;
  *)
    [ -z "$link_for" ] || { echo "error: --link-for takes aarch64-linux or arm64-macos (got $link_for)" >&2; exit 2; }
    echo "error: run this on AArch64 Linux or Apple Silicon macOS (got $host_os_arch)" >&2
    exit 2
    ;;
esac

out=build/aarch64${link_for:+-$link_for}
keys=$out/keys
mkdir -p "$keys"
jobs=${JOBS:-$(nproc 2>/dev/null || sysctl -n hw.ncpu)}
compiler_sum=$(sha256sum < "$given")
target=(--target "$rattle_target")

if [ ! -x build/cargo/release/antt ]; then
  # CARGO_TARGET_DIR, from steps.sh, puts it at build/cargo/release/antt.
  env -C ../antt cargo build --release --package antt \
    --config profile.release.lto=false --config profile.release.codegen-units=16
fi
[ -d build/mounts ] || bash bootstrap/mounts/generate.sh
generate_sources

sum() {
  { printf '%s\n' "$compiler_sum"; for word; do
      if [ -f "$word" ]; then sha256sum < "$word"; else printf '%s\n' "$word"; fi
    done; } | sha256sum | cut -d ' ' -f 1
}

fresh() {
  [ -f "$keys/$1" ] && [ "$(cat "$keys/$1")" = "$2" ]
}

crate_files() {
  find "$(dirname "$(root "$1")")" "${1%:*}/specs" -type f 2> /dev/null | sort
}

dependency_files() {
  local dependency
  for dependency in $(dependencies "$1"); do
    echo "$out/$(name "$dependency").interface" "$out/$(name "$dependency").codegen-interface"
  done
}

# A crate's interfaces, then its MIR. Both see the aarch64-linux cfg.
front() {
  local own=$out/$(name "$1") key
  key=$(sum front "$1" $(crate_files "$1") $(dependency_files "$1"))
  fresh "$(name "$1").front" "$key" && [ -f "$own.mir" ] && [ -f "$own.codegen-interface" ] && return
  rm -f "$keys/$(name "$1").front"
  source_step "$given" "$out" "$1" interface --codegen-output "$own.rtc" "${target[@]}"
  ln -f "$own.rtc" "$own.codegen-interface"
  source_step "$given" "$out" "$1" mir "${target[@]}"
  echo "$key" > "$keys/$(name "$1").front"
  echo "  $(name "$1")"
}

run_all() {
  local function=$1 crate job jobs_running=() failed=0
  shift
  for crate; do
    if [ ${#jobs_running[@]} -ge "$jobs" ]; then
      wait "${jobs_running[0]}" || failed=1
      jobs_running=("${jobs_running[@]:1}")
    fi
    "$function" "$crate" &
    jobs_running+=($!)
  done
  for job in "${jobs_running[@]}"; do wait "$job" || failed=1; done
  return $failed
}

all=$(crates compiler/cli/rattle)
declare -A depth
for crate in $all; do
  above_all=0
  for dependency in $(dependencies "$crate"); do
    above_all=$((depth[$dependency] + 1 > above_all ? depth[$dependency] + 1 : above_all))
  done
  depth[$crate]=$above_all
done

write_mir() {
  echo "MIR"
  phase=$SECONDS
  for level in $(printf '%s\n' "${depth[@]}" | sort -n -u); do
    run_all front $(for crate in $all; do [ "${depth[$crate]}" -ne "$level" ] || echo "$crate"; done)
  done

  shims_key=$(sum shims $(crate_files compiler/antt) $(dependency_files compiler/antt))
  if ! fresh antt.shims "$shims_key" || [ ! -f "$out/antt.shims" ]; then
    source_step "$given" "$out" compiler/antt shims "${target[@]}"
    echo "$shims_key" > "$keys/antt.shims"
  fi
  echo "MIR took $((SECONDS - phase)) seconds"
}

build_facade() {
  echo "Facade"
  phase=$SECONDS
  facade=$out/facade
  mkdir -p "$facade/shared"
  # lay_out_image's workspace, so that antt's symbols hash the same paths, with one more member.
  sed '/^\[\[bin\]\]/,/^$/d; s/^\[workspace\]/[workspace]\nmembers = ["shared"]/' bootstrap/image/Cargo.toml > "$facade/Cargo.toml.new"
  cmp -s "$facade/Cargo.toml.new" "$facade/Cargo.toml" && rm "$facade/Cargo.toml.new" || mv "$facade/Cargo.toml.new" "$facade/Cargo.toml"
  install -m 644 ../antt/Cargo.lock "$facade/Cargo.lock"
  ln -sfn ../../../../antt "$facade/antt"
  ln -sfn ../../../compiler/antt-facade "$facade/facade"
  install -m 644 bootstrap/image/allocator.rs "$facade/shared/allocator.rs"
  cmp -s "$out/antt.shims" "$facade/shared/antt.shims" || install -m 644 "$out/antt.shims" "$facade/shared/antt.shims"
  cat > "$facade/shared/Cargo.toml" << 'EOF2'
# Written by dev/aarch64-native.sh: bootstrap/image as a shared library for the ARM64 back end.
[package]
name = "antt_facade_shared"
edition = "2024"

[lib]
name = "antt_facade"
crate-type = ["cdylib"]
path = "lib.rs"

[dependencies]
antt-facade = { path = ".." }
EOF2
  cat > "$facade/shared/lib.rs" << 'EOF2'
//! Written by dev/aarch64-native.sh. The compiler binds each shim by its symbol.

mod allocator;

#[path = "antt.shims"]
mod shims;

#[global_allocator]
static ALLOCATOR: allocator::Allocator = allocator::Allocator;
EOF2
  env -C ../antt cargo build --release --manifest-path "$PWD/$facade/Cargo.toml" --package antt_facade_shared \
    --target-dir "$PWD/build/cargo/aarch64-facade" \
    > "$out/facade.log" 2>&1 || { cat "$out/facade.log" >&2; exit 1; }
  install -m 755 "build/cargo/aarch64-facade/release/$facade_lib" "$out/$facade_lib"
  echo "Facade took $((SECONDS - phase)) seconds"
}

link_compiler() {
  echo "Link"
  phase=$SECONDS
  mirs=$(for crate in $all; do echo "$out/$(name "$crate").mir"; done)
  ${RUN_UNDER:-} "$given" arm64-link --library-crates core,os,access,heap,global,alloc,std \
    --crate-name rattle --output "$out/rattle.link" --unproved "${target[@]}" \
    --image "$image" $mirs
  require_plain_files "$out/rattle.link"
  chmod +x "$out/rattle.link"
  echo "Link took $((SECONDS - phase)) seconds"
}

start=$SECONDS
if [ -n "$linked" ]; then
  install -m 644 "$linked/antt.shims" "$out/antt.shims"
  build_facade
  install -m 755 "$linked/rattle" "$out/rattle"
  given=$PWD/$out/rattle
  echo "The new compiler makes itself again"
  write_mir
  link_compiler
  for made in rattle.link:rattle antt.shims:antt.shims; do
    cmp "$out/${made%:*}" "$linked/${made#*:}" || { echo "error: the new compiler doesn't make itself again" >&2; exit 1; }
  done
  rm "$out/rattle.link"
else
  write_mir
  [ -n "$link_for" ] || build_facade
  link_compiler
  mv --no-target-directory "$out/rattle.link" "$out/rattle"
fi
echo "$out/rattle is a dev compiler ($rattle_target) that no theorem covers, made in $((SECONDS - start)) seconds."
