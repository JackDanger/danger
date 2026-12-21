#!/bin/bash
set -euo pipefail

usage="usage: compile.sh --crate NAME --output EXECUTABLE [--target x86_64|aarch64] [--target-cpu NAME] [--target-feature +NAME[,..]] [--opt LEVEL] [--no-alias-attributes] [--no-inline-hints] [--machine acquire-release|weak] [--unwind] [--hosted [--shims FILE]] MIR...
       compile.sh --verified PROGRAM --sha256 HEX [--references FILE]... [--features FILE]... --output EXECUTABLE [OPTION]...

The second form compiles the whole program that \`rattle verdict --mir\` verified, once its SHA-256 is
HEX; see \`mir-llvm emit\`. --unwind is for MIR from \`rattle mir --panic unwind\`, with each file's facts
beside it, and links an unwind program: the runtime with unwind tables,
runtime/unwind.c and the vendored libunwind, which runtime/unwinder.sh builds once per target into
UNWINDER_CACHE (default target/unwinder), and the header the unwinder finds frames by. Each MIR's
inline and cold hints are read from MIR.inline beside it; --no-inline-hints is for MIR from a
compiler that writes none.
--machine weak, for a build whose semantics include Weak, makes a Relaxed store a plain str on
AArch64 (mir-llvm's usage).
--hosted writes EXECUTABLE as one relocatable object, the program and runtime/hosted.c joined by
ld.lld -r, for a link with libc and the foreign code it calls: that object defines main, and libc's
memcpy, memset, exit and threads serve it. --shims FILE names the file of extern \"Rust\" shims that
\`rattle shims\` wrote (mir-llvm's usage).

The libm functions that LLVM calls on a core without the instruction, such as floor and fma on
x86-64 before v3, are musl's (runtime/musl), with roundeven in runtime.c.

The program runs on any core of its target's baseline, as rustc's x86_64- and
aarch64-unknown-linux-gnu builds do: on AArch64 that is v8.0 with outline atomics, which call
compiler-rt's helpers (runtime/outline_atomics.sh) that use LSE when the core has it. Unless --target-cpu or --target-feature say otherwise, as
rustc's -C target-cpu and -C target-feature do: on AArch64 an acquire load is \`ldar\`, and \`ldapr\`,
which faults on a core without RCpc such as Cortex-A72, only with --target-cpu native or
neoverse-n1 or --target-feature +rcpc. The runtime and the unwinder are built for the baseline."
crate= verdict= output= target=x86_64 opt=3 unwind=false hosted=false lto=true inputs=() emit_options=() target_cpu= target_features=
while [ $# -gt 0 ]; do
  case $1 in
    --crate) crate=$2; shift 2 ;;
    --output) output=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --opt) opt=$2; shift 2 ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    --target-feature) target_features=$2; shift 2 ;;
    --no-lto) lto=false; shift ;;
    --no-alias-attributes|--no-inline-hints) emit_options+=("$1"); shift ;;
    --unwind) unwind=true emit_options+=("$1"); shift ;;
    --hosted) hosted=true emit_options+=("$1"); shift ;;
    --shims) emit_options+=("$1" "$2"); shift 2 ;;
    --verified) verdict=$2; shift 2 ;;
    --sha256|--references|--machine|--features) emit_options+=("$1" "$2"); shift 2 ;;
    *) inputs+=("$1"); shift ;;
  esac
done
if [ -n "$verdict" ]; then
  [ -z "$crate" ] && [ -n "$output" ] && [ ${#inputs[@]} -eq 0 ] || { echo "$usage" >&2; exit 2; }
  program=(--verified "$verdict")
else
  [ -n "$crate" ] && [ -n "$output" ] && [ ${#inputs[@]} -gt 0 ] || { echo "$usage" >&2; exit 2; }
  program=(--crate "$crate" "${inputs[@]}")
fi

here=$(dirname "$(realpath "$0")")
tool=${MIR_LLVM:-$here/target/release/mir-llvm}
if [ -n "${CLANG:-}" ]; then
  clang=$CLANG
else
  clang=clang-19
  for cand in clang-19 clang-20 clang-18 clang; do
    if command -v "$cand" >/dev/null 2>&1; then
      clang=$cand
      break
    fi
  done
fi
if [ -n "${LLD:-}" ]; then
  lld=$LLD
else
  lld=ld.lld
  for cand in ld.lld ld.lld-19 ld.lld-20 ld.lld-18; do
    if command -v "$cand" >/dev/null 2>&1; then
      lld=$cand
      break
    fi
  done
fi
case $target in
  x86_64) triple=x86_64-unknown-linux-gnu cpu=${CPU:-x86-64-v3} ;;
  aarch64) triple=aarch64-unknown-linux-gnu cpu=${CPU:-armv8-a} ;;
  *) echo "no target $target" >&2; exit 2 ;;
esac
target_flags=()
[ "$target" = aarch64 ] && target_flags=(-moutline-atomics)
program_machine=(-march=$cpu ${target_flags[@]+"${target_flags[@]}"})
if [ -n "$target_cpu" ]; then
  case $target in
    aarch64) program_machine=(-mcpu=$target_cpu ${target_flags[@]+"${target_flags[@]}"}) ;;
    *) program_machine=(-march=$target_cpu) ;;
  esac
fi
for feature in ${target_features//,/ }; do
  case $feature in
    +*) program_machine+=(-Xclang -target-feature -Xclang "$feature") ;;
    -*) program_machine+=(-Xclang -target-feature -Xclang "$feature") ;;
    *) echo "a target feature is +NAME or -NAME: $feature" >&2; exit 2 ;;
  esac
done

emit_options+=(--target-cpu "${target_cpu:-$cpu}")
[ -n "$target_features" ] && emit_options+=(--target-feature "$target_features")
"$tool" emit --target "$target" ${emit_options[@]+"${emit_options[@]}"} --output "$output.ll" "${program[@]}"
if [ "$hosted" = true ]; then
  "$clang" --target=$triple "${program_machine[@]}" -O"$opt" -fPIC -c "$output.ll" -o "$output.program.o"
  "$clang" --target=$triple -march=$cpu ${target_flags[@]+"${target_flags[@]}"} -O2 -fPIC -fno-stack-protector -c "$here/runtime/hosted.c" -o "$output.hosted.o"
  "$lld" -r "$output.program.o" "$output.hosted.o" -o "$output"
  exit 0
fi
lto_flags=()
if [ "$lto" = true ] && [ "$hosted" = false ] && [ "$opt" != 0 ] && [ "$opt" != 1 ]; then
  lto_flags=(-flto)
fi
"$clang" --target=$triple "${program_machine[@]}" -O"$opt" ${lto_flags[@]+"${lto_flags[@]}"} -c "$output.ll" -o "$output.o"
runtime_flags=(--target=$triple -march=$cpu ${target_flags[@]+"${target_flags[@]}"} -O2 -ffreestanding -fno-builtin -fno-stack-protector -fno-pic)
unwinder=() link_flags=() atomics=()
if [ "$target" = aarch64 ]; then
  atomics_cache=${UNWINDER_CACHE:-$here/target/unwinder}/outline-atomics
  "$here/runtime/outline_atomics.sh" --output "$atomics_cache"
  atomics=("$atomics_cache/liboutline_atomics.a")
fi
if [ "$unwind" = true ]; then
  runtime_flags+=(-funwind-tables)
  cache=${UNWINDER_CACHE:-$here/target/unwinder}/$target-$cpu
  CPU=$cpu "$here/runtime/unwinder.sh" --target "$target" --output "$cache"
  unwinder=("$cache/unwind.o" "$cache/libunwind.a")
  link_flags=(-Wl,--eh-frame-hdr)
fi
"$clang" "${runtime_flags[@]}" -c "$here/runtime/runtime.c" -o "$output.runtime.o"
builtins=()
for source in "$here"/runtime/compiler-rt/*.c; do
  object="$output.$(basename "${source%.c}").o"
  "$clang" "${runtime_flags[@]}" -c "$source" -o "$object"
  builtins+=("$object")
done
for source in "$here"/runtime/musl/*.c; do
  object="$output.musl-$(basename "${source%.c}").o"
  "$clang" "${runtime_flags[@]}" -I"$here/runtime/musl/include" -c "$source" -o "$object"
  builtins+=("$object")
done
"$clang" --target=$triple "${program_machine[@]}" -O"$opt" ${lto_flags[@]+"${lto_flags[@]}"} -static -nostdlib -fuse-ld=lld ${link_flags[@]+"${link_flags[@]}"} "$output.o" "$output.runtime.o" ${builtins[@]+"${builtins[@]}"} \
  ${unwinder[@]+"${unwinder[@]}"} ${atomics[@]+"${atomics[@]}"} -o "$output"
