#!/bin/bash
set -euo pipefail

usage="usage: outline_atomics.sh --output DIRECTORY

Builds compiler-rt's AArch64 outline atomics, the __aarch64_cas, swp, ldadd, ldclr, ldeor and ldset
helpers that an AArch64 build with +outline-atomics calls, as rustc's aarch64-unknown-linux-gnu does,
into DIRECTORY/liboutline_atomics.a, from the vendored compiler-rt/aarch64/lse.S, one object for
each operation, size and ordering. Each helper uses LSE when runtime.c found it in AT_HWCAP, and
exclusive loads and stores otherwise. It builds them again only when a source changed."
output=
while [ $# -gt 0 ]; do
  case $1 in
    --output) output=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$output" ] || { echo "$usage" >&2; exit 2; }
here=$(dirname "$(realpath "$0")")
clang=${CLANG:-clang-19}
archiver=${LLVM_AR:-}
for candidate in llvm-ar-19 llvm-ar ar; do
  if [ -z "$archiver" ] && command -v "$candidate" > /dev/null; then archiver=$candidate; fi
done
source=$here/compiler-rt
flags=(--target=aarch64-unknown-linux-gnu -march=armv8-a -O2 -ffreestanding -fno-pic -I"$source")
stamp=$( { echo "${flags[*]}"; cat "$0" "$source/aarch64/lse.S" "$source/assembly.h"; } | sha256sum | cut -c1-16)
mkdir -p "$output"
exec 9> "$output.lock"
flock -w 600 9 || { echo "outline_atomics.sh: $output is locked" >&2; exit 1; }
[ -f "$output/stamp" ] && [ "$(cat "$output/stamp")" = "$stamp" ] && exit 0
find "$output" -maxdepth 1 -type f -delete
objects=()
for operation in cas swp ldadd ldclr ldeor ldset; do
  sizes="1 2 4 8"
  [ $operation = cas ] && sizes="1 2 4 8 16"
  for size in $sizes; do
    for model in 1 2 3 4 5; do
      object=$output/$operation$size.$model.o
      "$clang" "${flags[@]}" -DL_$operation -DSIZE=$size -DMODEL=$model -c "$source/aarch64/lse.S" -o "$object"
      objects+=("$object")
    done
  done
done
"$archiver" rcs "$output/liboutline_atomics.a" "${objects[@]}"
echo "$stamp" > "$output/stamp"
