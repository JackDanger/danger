#!/bin/bash
set -euo pipefail

usage="usage: unwinder.sh --target x86_64|aarch64 --output DIRECTORY

Builds what an unwind program links beside runtime.c: the vendored LLVM libunwind, freestanding, as
DIRECTORY/libunwind.a, and unwind.c, which gives libunwind what it needs from a C library and holds
the personality function, as DIRECTORY/unwind.o. It builds them again only when a source changed."
target= output=
while [ $# -gt 0 ]; do
  case $1 in
    --target) target=$2; shift 2 ;;
    --output) output=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$target" ] && [ -n "$output" ] || { echo "$usage" >&2; exit 2; }
here=$(dirname "$(realpath "$0")")
clang=${CLANG:-clang-19}
archiver=${LLVM_AR:-}
for candidate in llvm-ar-19 llvm-ar ar; do
  if [ -z "$archiver" ] && command -v "$candidate" > /dev/null; then archiver=$candidate; fi
done
case $target in
  x86_64) triple=x86_64-unknown-linux-gnu cpu=${CPU:-x86-64-v3} headers=() machine=() ;;
  aarch64)
    triple=aarch64-unknown-linux-gnu cpu=${CPU:-armv8-a} machine=(-moutline-atomics)
    headers=(-isystem /usr/aarch64-linux-gnu/include)
    ;;
  *) echo "no target $target" >&2; exit 2 ;;
esac
source=$here/libunwind
flags=(--target=$triple -march=$cpu "${machine[@]}" -O2 -ffreestanding -fno-builtin -fno-stack-protector -fno-pic -funwind-tables)
libunwind_flags=("${flags[@]}" -fno-exceptions -fno-rtti -D_LIBUNWIND_IS_NATIVE_ONLY -DNDEBUG
  -D_LIBUNWIND_USE_DLADDR=0 -D_LIBUNWIND_NO_HEAP -D_LIBUNWIND_REMEMBER_STACK_ALLOC -I"$source/include" "${headers[@]}")
stamp=$( { echo "$cpu ${flags[*]}"; cat "$0" "$here/unwind.c" "$source"/src/* "$source"/include/*.h; } | sha256sum | cut -c1-16)
mkdir -p "$output"
exec 9> "$output.lock"
flock -w 600 9 || { echo "unwinder.sh: $output is locked" >&2; exit 1; }
[ -f "$output/stamp" ] && [ "$(cat "$output/stamp")" = "$stamp" ] && exit 0
find "$output" -maxdepth 1 -type f -delete
for unit in libunwind.cpp UnwindLevel1.c UnwindLevel1-gcc-ext.c UnwindRegistersSave.S UnwindRegistersRestore.S; do
  language=()
  case $unit in *.cpp) language=(-nostdinc++ -std=c++17) ;; esac
  "$clang" "${libunwind_flags[@]}" "${language[@]}" -c "$source/src/$unit" -o "$output/${unit%.*}.o"
done
"$archiver" rcs "$output/libunwind.a" "$output"/libunwind.o "$output"/UnwindLevel1.o "$output"/UnwindLevel1-gcc-ext.o \
  "$output"/UnwindRegistersSave.o "$output"/UnwindRegistersRestore.o
"$clang" "${flags[@]}" -I"$source/include" -c "$here/unwind.c" -o "$output/unwind.o"
echo "$stamp" > "$output/stamp"
