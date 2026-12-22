#!/bin/bash
set -uo pipefail

usage="usage: unchanged.sh --before COMPILER SOURCES --after COMPILER SOURCES --mir-llvm DIR --work DIR PROGRAM.rs...

Run on the build host. Builds each program in release mode with two compilers of the fork, each with
the library from its own SOURCES (a rattle/ folder), and checks that a change left them alone: the
Rattle O3 executables, the program's MIR after its version line, and the LLVM IR that mir-llvm
emits must be byte for byte the same. DIR is a built tools/mir-llvm. Exits 1 if any differs."

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
before=() after=() mir_llvm= work= programs=()
while [ $# -gt 0 ]; do
  case $1 in
    --before) before=("$2" "$3"); shift 3 ;;
    --after) after=("$2" "$3"); shift 3 ;;
    --mir-llvm) mir_llvm=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) programs+=("$1"); shift ;;
  esac
done
[ ${#before[@]} -eq 2 ] && [ ${#after[@]} -eq 2 ] && [ -n "$mir_llvm" ] && [ -n "$work" ] &&
  [ ${#programs[@]} -gt 0 ] || { echo "$usage" >&2; exit 2; }

declare -A below=([core]="" [os]=core [access]=core,os [heap]=core,access,os [global]=core [alloc]=core,global
  [std]=core,access,alloc,global,heap,os)

rattle_o3() {
  local compiler=$1 sources=$2 program=$3 output=$4 name crates=() crate
  name=$(basename "$program" .rs)
  for crate in core os access heap global alloc std; do
    crates+=("$crate=$sources/library/$crate/src/lib.rt${below[$crate]:+,${below[$crate]}}")
  done
  "$compiler" build --unproved -O3 --no-debug-assertions "$name" --edition "$name/2021" \
    --library-crates core,os,access,heap,global,alloc,std --crate-name "$name" --output "$output" \
    "${crates[@]}" "$name=$program,core,std"
}

build() {
  local side=$1 compiler=$2 sources=$3 program=$4 name log
  name=$(basename "$program" .rs)
  mkdir -p "$work/$side"
  log=$work/$side/$name.rattle-o3.log
  rattle_o3 "$compiler" "$sources" "$program" "$work/$side/$name.rattle-o3" > "$log" 2>&1 ||
    { echo "$name: the $side Rattle O3 build failed; see $log"; return 1; }
  log=$work/$side/$name.llvm.log
  RATTLE=$compiler RATTLE_SOURCES=$sources RATTLE_LIBRARY=$work/no-bazel-library MIR_LLVM=$mir_llvm \
    MIR_CACHE=$work/$side-library bash "$root/scripts/rattle-build.sh" --backend llvm --release \
    "$program" "$work/$side/$name.llvm" > "$log" 2>&1 ||
    { echo "$name: the $side LLVM build failed; see $log"; return 1; }
}

same() {
  local label=$1 left=$2 right=$3 skip=${4:-1}
  if [ ! -f "$left" ] || [ ! -f "$right" ]; then
    echo "  $label: MISSING"
    return 1
  fi
  if cmp -s <(tail -n +"$skip" "$left") <(tail -n +"$skip" "$right"); then
    echo "  $label: identical ($(stat -c %s "$right") bytes)"
  else
    echo "  $label: DIFFERS"
    return 1
  fi
}

mkdir -p "$work"
differ=0
for program in "${programs[@]}"; do
  name=$(basename "$program" .rs)
  echo "$name"
  build before "${before[@]}" "$program" && build after "${after[@]}" "$program" || { differ=1; continue; }
  same "Rattle O3 executable" "$work/before/$name.rattle-o3" "$work/after/$name.rattle-o3" || differ=1
  same "MIR" "$work/before/$name.llvm.rtm" "$work/after/$name.llvm.rtm" 2 || differ=1
  same "LLVM IR" "$work/before/$name.llvm.ll" "$work/after/$name.llvm.ll" || differ=1
done
exit $differ
