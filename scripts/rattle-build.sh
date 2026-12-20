#!/usr/bin/env bash
set -euo pipefail

usage="usage: rattle-build.sh --backend rattle|rattle-o3|llvm [--target x86_64|aarch64] [--release] [--target-cpu NAME] [--feature NAME]... SOURCE.rs OUTPUT

Builds a single-file Danger native program with the Rattle fork, on the build host. With --release,
the program is built without debug assertions, so its integer overflow wraps as in Rust's release
builds; otherwise it panics. --target-cpu sets the processor that LLVM builds may assume.
  RATTLE          the compiler (default ~/rattle/rattle/build/rattle)
  RATTLE_SOURCES  the fork's rattle/ directory (default ~/rattle/rattle)
  RATTLE_LIBRARY  the built standard library (default \$RATTLE_SOURCES/bazel-bin/library)
  MIR_LLVM        a copy of the fork's tools/mir-llvm, built with cargo (default ~/dg/mir-llvm)
  MIR_CACHE       where the library's MIR is kept between builds (default ~/dg/mir)"

backend= target=x86_64 release= target_cpu= features=() positional=()
while [ $# -gt 0 ]; do
  case $1 in
    --backend) backend=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --feature) features+=("$2"); shift 2 ;;
    --release) release=1; shift ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -eq 2 ] && [ -n "$backend" ] || { echo "$usage" >&2; exit 2; }
source_file=${positional[0]} output=${positional[1]}
name=$(basename "$source_file" .rs)

rattle=${RATTLE:-$HOME/rattle/rattle/build/rattle}
sources=${RATTLE_SOURCES:-$HOME/rattle/rattle}
library=${RATTLE_LIBRARY:-$sources/bazel-bin/library}
mir_llvm=${MIR_LLVM:-$HOME/dg/mir-llvm}
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")

options=(--edition "$name/2021")
for feature in "${features[@]}"; do options+=(--feature "$name/$feature"); done
if [ -n "$release" ]; then options+=(--no-debug-assertions "$name"); fi

case $backend in
  rattle|rattle-o3)
    [ "$target" = x86_64 ] || { echo "Rattle's own back end targets x86-64 only" >&2; exit 2; }
    named=()
    for crate in "${crates[@]}"; do named+=("$crate=$library/$crate/$crate.rti"); done
    optimize=()
    [ "$backend" = rattle-o3 ] && optimize=(-O3)
    "$rattle" build --unproved "${optimize[@]}" "${options[@]}" --crate-name "$name" --output "$output" \
      --library-crates "$crate_list" "${named[@]}" "$name=$source_file,core,std" 2> >(grep -v '^note: this build checks no proof' >&2)
    ;;
  llvm)
    declare -A below=([core]="" [os]="core" [access]="core os" [heap]="core access os" [global]="core"
      [alloc]="core global" [std]="core access alloc global heap os")
    interfaces() {
      for crate in "$@"; do echo --interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc"; done
    }
    write_mir() {
      local crate=$1 root=$2 out=$3
      shift 3
      "$rattle" mir --crate-name "$crate" --output "$out" --library-crates "$crate_list" "$@" "$root"
    }
    toolchain=$(cat "$rattle" "$library/std/std.rti" | sha256sum | cut -c1-16)
    cache=${MIR_CACHE:-$HOME/dg/mir}/$toolchain
    mkdir -p "$cache"
    library_mir=()
    for crate in "${crates[@]}"; do
      if [ ! -s "$cache/$crate.rtm" ]; then
        write_mir "$crate" "$sources/library/$crate/src/lib.rt" "$cache/$crate.rtm.$$" $(interfaces ${below[$crate]})
        mv -- "$cache/$crate.rtm.$$" "$cache/$crate.rtm"
      fi
      library_mir+=("$cache/$crate.rtm")
    done
    write_mir "$name" "$source_file" "$output.rtm" "${options[@]}" $(interfaces "${crates[@]}")
    MIR_LLVM=$mir_llvm/target/release/mir-llvm CPU=${target_cpu:-${CPU:-}} "$mir_llvm/compile.sh" --crate "$name" --target "$target" \
      --output "$output" "${library_mir[@]}" "$output.rtm"
    ;;
  *) echo "$usage" >&2; exit 2 ;;
esac
