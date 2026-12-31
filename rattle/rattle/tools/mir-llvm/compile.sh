#!/bin/bash
# Modified by Jack Danger for Danger, 2026.
set -euo pipefail

usage="usage: compile.sh --crate NAME --output EXECUTABLE [--target x86_64|aarch64|riscv64] [--target-cpu NAME] [--target-feature +NAME[,..]] [--opt LEVEL] [--no-alias-attributes] [--no-inline-hints] [--machine acquire-release|weak] [--unwind | --unwind-as-rust] [--hosted [--shims FILE]] MIR...
       compile.sh --verified PROGRAM --sha256 HEX [--references FILE]... [--features FILE]... [--hints FILE]... --output EXECUTABLE [OPTION]...

The second form compiles the whole program that \`rattle verdict --mir\` verified, once its SHA-256 is
HEX; see \`mir-llvm emit\`. --unwind is for MIR from \`rattle mir --panic unwind\`, with each file's facts
beside it, and links an unwind program: the runtime with unwind tables,
runtime/unwind.c and the vendored libunwind, which runtime/unwinder.sh builds once per target into
UNWINDER_CACHE (default target/unwinder), and the header the unwinder finds frames by. With --hosted
the unwinder is the C library's, which the final link takes from libgcc. --unwind-as-rust is --unwind
where the Rust crates' own \`unsafe\` functions unwind too (mir-llvm's usage). Each MIR's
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

Freestanding links compile up to four runtime objects concurrently.
DANGER_JOBS, PARALLEL, CARGO_BUILD_JOBS and NUM_JOBS can lower the cap.
Set DANGER_JOBS=1 for a serial runtime build.

The program runs on any core of its target's baseline, as rustc's x86_64- and
aarch64-unknown-linux-gnu builds do: on AArch64 that is v8.0 with outline atomics, which call
compiler-rt's helpers (runtime/outline_atomics.sh) that use LSE when the core has it. Unless --target-cpu or --target-feature say otherwise, as
rustc's -C target-cpu and -C target-feature do: on AArch64 an acquire load is \`ldar\`, and \`ldapr\`,
which faults on a core without RCpc such as Cortex-A72, only with --target-cpu native or
neoverse-n1 or --target-feature +rcpc. The runtime and the unwinder are built for the baseline."
crate= verdict= mir_sha256= output= response_file= target=x86_64 opt=3 unwind=false hosted=false library=false lto=true inputs=() emit_options=() target_cpu= target_features=
while [ $# -gt 0 ]; do
  case $1 in
    --crate) crate=$2; shift 2 ;;
    --output) output=$2; shift 2 ;;
    --response-file) response_file=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --opt) opt=$2; shift 2 ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    --target-feature) target_features=$2; shift 2 ;;
    --no-lto) lto=false; shift ;;
    --no-alias-attributes|--no-inline-hints) emit_options+=("$1"); shift ;;
    --unwind|--unwind-as-rust) unwind=true emit_options+=("$1"); shift ;;
    --hosted) hosted=true emit_options+=("$1"); shift ;;
    --lib) library=true emit_options+=("$1"); shift ;;
    --shims) emit_options+=("$1" "$2"); shift 2 ;;
    --verified) verdict=$2; shift 2 ;;
    --mir-sha256) mir_sha256=$2; shift 2 ;;
    --sha256|--references|--machine|--features|--hints|--proof-facts) emit_options+=("$1" "$2"); shift 2 ;;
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
  for cand in clang-19 clang-20 clang-18 /opt/homebrew/opt/llvm/bin/clang /usr/local/opt/llvm/bin/clang clang; do
    if command -v "$cand" >/dev/null 2>&1 || [ -x "$cand" ]; then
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
  if ! command -v "$lld" >/dev/null 2>&1 && command -v rustc >/dev/null 2>&1; then
    sysroot=$(rustc --print sysroot 2>/dev/null || true)
    for cand in "$sysroot"/lib/rustlib/*/bin/gcc-ld/ld.lld; do
      if [ -x "$cand" ]; then
        lld=$cand
        break
      fi
    done
  fi
fi
if [ "$(uname -s)" = Darwin ] && [ "$target" = aarch64 ] && [ -z "$verdict" ] && [ -z "${DANGER_LINUX_ELF:-}" ]; then
  mac_cpu=${target_cpu:-${CPU:-apple-m1}}
  case "$mac_cpu" in
    ""|armv*|arm64*|native) mac_cpu=apple-m1 ;;
  esac
  mac_features=+crc,+crypto,+neon
  [ -z "$target_features" ] || mac_features="$mac_features,$target_features"
  mac_datalayout="e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
  mac_emit_opts=(--target aarch64 --target-triple arm64-apple-macosx14.0.0 --target-datalayout "$mac_datalayout" --target-cpu "$mac_cpu" --target-feature "$mac_features")
  if [ "$hosted" = false ]; then
    mac_emit_opts+=(--hosted)
  fi
  "$tool" emit "${program[@]}" "${mac_emit_opts[@]}" ${emit_options[@]+"${emit_options[@]}"} --output "$output.ll"
  mac_lto_flags=()
  if [ "$lto" = true ] && [ "$opt" != 0 ] && [ "$opt" != 1 ]; then
    mac_lto_flags=(-flto=thin)
  fi
  "$clang" -O"$opt" -mcpu="$mac_cpu" ${mac_lto_flags[@]+"${mac_lto_flags[@]}"} -fPIC -Wno-override-module -c "$output.ll" -o "$output.program.o"
  hosted_flags=(-mcpu="$mac_cpu" -O2 ${mac_lto_flags[@]+"${mac_lto_flags[@]}"} -fPIC -fno-stack-protector)
  [ "$unwind" = false ] || hosted_flags+=(-DRATTLE_UNWINDS -funwind-tables)
  [ "$library" = false ] || hosted_flags+=(-DRATTLE_LIBRARY)
  "$clang" "${hosted_flags[@]}" -c "$here/runtime/hosted.c" -o "$output.hosted.o"
  if [ "$library" = true ]; then
    ld -r "$output.program.o" "$output.hosted.o" -o "$output"
  elif [ "$hosted" = true ]; then
    if [ -n "$response_file" ]; then
      printf '%s\n' "$output.program.o" "$output.hosted.o" > "$response_file"
    else
      ld -r "$output.program.o" "$output.hosted.o" -o "$output"
    fi
  else
    mac_link_lto=()
    if [ "${#mac_lto_flags[@]}" -gt 0 ]; then
      mac_link_lto=(-flto=thin)
    fi
    "$clang" -O"$opt" -mcpu="$mac_cpu" ${mac_link_lto[@]+"${mac_link_lto[@]}"} "$output.program.o" "$output.hosted.o" -lpthread -o "$output"
  fi
  exit 0
fi
case $target in
  x86_64) triple=x86_64-unknown-linux-gnu cpu=${CPU:-x86-64-v3} ;;
  aarch64)
    triple=aarch64-unknown-linux-gnu cpu=${CPU:-armv8-a}
    # Older callers pass --target-cpu through CPU. Clang distinguishes
    # processor names (-mcpu) from architecture names (-march).
    if [[ $cpu != armv* && $cpu != arm64* ]]; then
      target_cpu=${target_cpu:-$cpu}
      cpu=armv8-a
    fi
    ;;
  riscv64) triple=riscv64-unknown-linux-gnu cpu=${CPU:-rv64gc} ;;
  *) echo "no target $target" >&2; exit 2 ;;
esac
target_flags=()
[ "$target" = aarch64 ] && target_flags=(-moutline-atomics)
if [ "$target" = riscv64 ]; then
  # A link-time build would take the ABI and the features from the IR, which names neither.
  # It has no stack probes either: `Target::stack_check` has the limit that this enforces.
  target_flags=(-mabi=lp64d -Werror=frame-larger-than) lto=false
  [ "$unwind" = false ] && [ "$hosted" = false ] || { echo "riscv64 has neither --unwind nor --hosted yet" >&2; exit 2; }
fi
program_machine=(-march=$cpu ${target_flags[@]+"${target_flags[@]}"})
if [ -n "$target_cpu" ]; then
  case $target in
    aarch64|riscv64) program_machine=(-mcpu=$target_cpu ${target_flags[@]+"${target_flags[@]}"}) ;;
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

# Clang tokenizes @response files, including paths with spaces.
write_response() {
  sed 's/[\\"]/\\&/g; s/^/"/; s/$/"/' > "$response_file"
}

if command -v sha256sum >/dev/null 2>&1; then
  hash_stdin() { sha256sum | cut -c1-64; }
  hash_cmd=sha256sum
else
  hash_stdin() { shasum -a 256 | cut -c1-64; }
  hash_cmd="shasum -a 256"
fi

# Content-hash cache for C runtime objects, keyed by compiler version, target,
# mode, flags, all runtime headers/includes, and each C source file's contents.
rt_cache_dir=${DANGER_LLVM_RUNTIME_CACHE:-${TMPDIR:-/tmp}/danger-llvm-rt-cache}
rt_base_key=
init_runtime_cache() {
  local clang_ver headers_hash mode panic_mode
  clang_ver=$("$clang" --version 2>/dev/null | head -n 1 || true)
  headers_hash=$(
    cd "$here/runtime" &&
    find . -type f \( -name '*.h' -o -name '*.inc' \) | LC_ALL=C sort |
    tr '\n' '\0' | { xargs -0 $hash_cmd 2>/dev/null || true; } | hash_stdin
  )
  mode=$([ "$hosted" = true ] && echo hosted || echo freestanding)
  panic_mode=$([ "$unwind" = true ] && echo unwind || echo abort)
  rt_base_key=$(printf '%s\0' \
    "$clang_ver" \
    "$triple" \
    "$mode" \
    "$panic_mode" \
    "$headers_hash" \
    ${1+"$@"} | hash_stdin)
}

runtime_cache_key() {
  local src=$1
  shift
  {
    printf '%s\0' "$rt_base_key" "${src#"$here/"}" ${1+"$@"}
    cat "$src"
  } | hash_stdin
}

publish_runtime_object() {
  local obj=$1 cached=$2 tmp
  [[ -f $obj ]] || return 0
  mkdir -p "$rt_cache_dir" 2>/dev/null || return 0
  tmp=$(mktemp "$cached.tmp.XXXXXX" 2>/dev/null) || return 0
  if cp -f "$obj" "$tmp" && mv -f "$tmp" "$cached"; then
    return 0
  fi
  rm -f "$tmp"
}

compile_hosted_runtime() {
  local object=$1 key cached included
  local hosted_flags=("${runtime_machine[@]}" -fPIC -fno-stack-protector)
  [ "$unwind" = false ] || hosted_flags+=(-DRATTLE_UNWINDS -funwind-tables)
  [ "$library" = false ] || hosted_flags+=(-DRATTLE_LIBRARY)
  init_runtime_cache "${hosted_flags[@]}"
  included=$(cat "$here/runtime/runtime.c" "$here/runtime/unwind.c" | hash_stdin)
  key=$(runtime_cache_key "$here/runtime/hosted.c" "$included")
  cached="$rt_cache_dir/$key.o"
  if [[ -f $cached ]]; then
    cp -f "$cached" "$object"
    return 0
  fi
  "$clang" "${hosted_flags[@]}" -c "$here/runtime/hosted.c" -o "$object"
  publish_runtime_object "$object" "$cached"
}

emit_options+=(--target-cpu "${target_cpu:-$cpu}")
[ -n "$target_features" ] && emit_options+=(--target-feature "$target_features")
# The runtime and unwinder use the target baseline. Program-only feature
# switches (in particular +lse) must not change the fallback C code.
runtime_machine=(--target="$triple" -march="$cpu" ${target_flags[@]+"${target_flags[@]}"} -O2)
if [ "$hosted" = true ] && [ "$library" = false ]; then
  shards=${SHARDS:-0}
  if [ "$shards" -eq 0 ]; then
    mir_bytes=0
    if [ -n "$verdict" ]; then
      mir_bytes=$(wc -c < "$verdict" | tr -d ' ')
    else
      mir_bytes=$(wc -c "${inputs[@]}" 2>/dev/null | tail -n 1 | awk '{print $1}')
    fi
    if [ "${mir_bytes:-0}" -gt 104857600 ]; then
      shards=512
    elif [ "${mir_bytes:-0}" -gt 31457280 ]; then
      shards=256
    elif [ "${mir_bytes:-0}" -gt 15728640 ]; then
      shards=128
    elif [ "${mir_bytes:-0}" -gt 5242880 ]; then
      shards=64
    fi
  fi
  if [ "$shards" -gt 1 ]; then
    shard_dir="$output.shards"
    rm -rf "$shard_dir"
    mkdir -p "$shard_dir/ll"
    shard_lto=()
    # Only the final link knows the output relocation model. With -r,
    # LLD can lower bitcode to non-PIC code even when passed -fPIC IR.
    if [[ -n $response_file && $lto == true && $opt != 0 && $opt != 1 ]]; then
      shard_lto=(-flto=thin)
    elif [[ $opt != 0 && $opt != 1 ]]; then
      emit_options+=(--shard-copies)
    fi
    jobs=${PARALLEL:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 8)}
    shard_cache=${DANGER_SHARD_CACHE:-$HOME/.cache/danger/llvm-shards}
    mkdir -p "$shard_cache"
    clang_ver=$("$clang" --version | head -n 1)
    shard_flags=(--target="$triple" "${program_machine[@]}" -O"$opt" ${shard_lto[@]+"${shard_lto[@]}"} -fPIC)
    driver_hash=$(sha256sum < "$0")
    cache_salt=$(printf '%s\0' "$clang_ver" "$driver_hash" "${shard_flags[@]}" | sha256sum)
    "$tool" emit --target "$target" ${emit_options[@]+"${emit_options[@]}"} \
      --shard-dir "$shard_dir/ll" --shards "$shards" \
      --shard-cache "$shard_cache" --cache-salt "$cache_salt" "${program[@]}"
    if [ -s "$shard_dir/ll/compile.txt" ]; then
      # xargs appends its source/cache pair as the last argument.
      # Pass the compiler and flags as separate arguments to the worker.
      xargs -a "$shard_dir/ll/compile.txt" -d '\n' -n 1 -P "$jobs" bash -c '
        set -euo pipefail
        IFS=$'\''\t'\'' read -r src cached <<< "${!#}"
        tmp="$cached.tmp.$$"
        "${@:1:$#-1}" -c "$src" -o "$tmp"
        mv -f "$tmp" "$cached"
      ' _ "$clang" "${shard_flags[@]}"
    fi
    compile_hosted_runtime "$output.hosted.o"
    if [ -n "$response_file" ]; then
      { cat "$shard_dir/ll/objects.txt"; printf '%s\n' "$output.hosted.o"; } | write_response
    else
      mapfile -t shard_objs < "$shard_dir/ll/objects.txt"
      "$lld" -r "${shard_objs[@]}" "$output.hosted.o" -o "$output"
    fi
    rm -rf "$shard_dir"
    exit 0
  fi
fi
if [ -n "$mir_sha256" ]; then
  # The crate's MIR is the last input: what is compiled is what was hashed when it was written.
  [ "$library" = true ] && [ "$hosted" = true ] || { echo "--mir-sha256 goes with --lib --hosted" >&2; exit 2; }
  found=$(hash_stdin < "${inputs[${#inputs[@]}-1]}")
  [ "$found" = "$mir_sha256" ] || { echo "the crate's MIR ${inputs[${#inputs[@]}-1]} has SHA-256 $found, not $mir_sha256" >&2; exit 1; }
fi
"$tool" emit --target "$target" ${emit_options[@]+"${emit_options[@]}"} --output "$output.ll" "${program[@]}"
if [ "$library" = true ] && [ "$hosted" = true ]; then
  # A library that foreign code links and starts: the program, the hosted runtime without main,
  # and the .danger.mir section, if any, that names what it was compiled from (DANGER_MIR_NOTE).
  "$clang" --target=$triple "${program_machine[@]}" -O"$opt" -fPIC -c "$output.ll" -o "$output.program.o"
  compile_hosted_runtime "$output.hosted.o"
  objects=("$output.program.o" "$output.hosted.o")
  if [ -n "${DANGER_MIR_NOTE:-}" ]; then
    "$clang" --target=$triple -x assembler -c -o "$output.mir.o" - <<END_OF_NOTE
  .section .danger.mir,"",@progbits
  .incbin "$DANGER_MIR_NOTE"
END_OF_NOTE
    objects+=("$output.mir.o")
  fi
  "$lld" -r "${objects[@]}" -o "$output"
  exit 0
fi
if [ "$library" = true ]; then
  # Library consumers can use any native linker. An unlinked -flto
  # output is LLVM bitcode, even when the output is named *.o.
  "$clang" --target=$triple "${program_machine[@]}" -O"$opt" -fPIC -c "$output.ll" -o "$output"
  exit 0
fi
if [ "$hosted" = true ]; then
  hosted_lto=()
  if [[ -n $response_file && $lto == true && $opt != 0 && $opt != 1 ]]; then
    hosted_lto=(-flto)
  fi
  "$clang" --target=$triple "${program_machine[@]}" -O"$opt" ${hosted_lto[@]+"${hosted_lto[@]}"} -fPIC -c "$output.ll" -o "$output.program.o"
  compile_hosted_runtime "$output.hosted.o"
  if [[ -n $response_file ]]; then
    printf '%s\n' "$output.program.o" "$output.hosted.o" | write_response
  else
    "$lld" -r "$output.program.o" "$output.hosted.o" -o "$output"
  fi
  exit 0
fi
lto_flags=()
if [ "$lto" = true ] && [ "$hosted" = false ] && [ "$opt" != 0 ] && [ "$opt" != 1 ]; then
  lto_flags=(-flto)
fi
codegen=(--target=$triple "${program_machine[@]}" -O"$opt" ${lto_flags[@]+"${lto_flags[@]}"})
runtime_flags=("${runtime_machine[@]}" -ffreestanding -fno-builtin -fno-stack-protector -fno-pic)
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
# Keep the original link order regardless of completion order. Use bounded
# batches so Bash 3.2 can wait for each status without wait -n.
runtime_jobs=4
for limit in "${DANGER_JOBS:-}" "${PARALLEL:-}" "${CARGO_BUILD_JOBS:-}" "${NUM_JOBS:-}" \
    "$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)"; do
  case $limit in
    1|2|3) if (( limit < runtime_jobs )); then runtime_jobs=$limit; fi ;;
    0*|*[!0-9]*) runtime_jobs=1 ;;
  esac
done
init_runtime_cache "${runtime_flags[@]}"
runtime_pids=()
runtime_miss_objs=()
runtime_miss_caches=()
wait_runtime() {
  local pid
  for pid in ${runtime_pids[@]+"${runtime_pids[@]}"}; do wait "$pid"; done
  runtime_pids=()
}
runtime_object() {
  local source=$1 object=$2 key cached
  shift 2
  key=$(runtime_cache_key "$source" ${1+"$@"})
  cached="$rt_cache_dir/$key.o"
  if [[ -f $cached ]]; then
    cp -f "$cached" "$object"
    return 0
  fi
  runtime_miss_objs+=("$object")
  runtime_miss_caches+=("$cached")
  if (( runtime_jobs == 1 )); then
    "$clang" "${runtime_flags[@]}" ${1+"$@"} -c "$source" -o "$object"
  else
    "$clang" "${runtime_flags[@]}" ${1+"$@"} -c "$source" -o "$object" &
    runtime_pids+=("$!")
    if (( ${#runtime_pids[@]} == runtime_jobs )); then wait_runtime; fi
  fi
}
save_runtime_cache() {
  local i
  for ((i = 0; i < ${#runtime_miss_objs[@]}; i++)); do
    publish_runtime_object "${runtime_miss_objs[$i]}" "${runtime_miss_caches[$i]}"
  done
}
# On failure or interruption, drain the current batch before the caller
# can remove its staging directory. A bare wait also covers a signal
# arriving between starting a compiler and recording its PID.
trap 'trap "" HUP INT TERM; wait' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
runtime_object "$here/runtime/runtime.c" "$output.runtime.o"
builtins=()
for source in "$here"/runtime/compiler-rt/*.c; do
  name=${source##*/}
  object="$output.${name%.c}.o"
  runtime_object "$source" "$object"
  builtins+=("$object")
done
for source in "$here"/runtime/musl/*.c; do
  name=${source##*/}
  object="$output.musl-${name%.c}.o"
  runtime_object "$source" "$object" -I"$here/runtime/musl/include"
  builtins+=("$object")
done
wait_runtime
save_runtime_cache
trap - EXIT HUP INT TERM
link=(-static -nostdlib -fuse-ld=lld ${link_flags[@]+"${link_flags[@]}"})
objects=("$output.runtime.o" ${builtins[@]+"${builtins[@]}"} ${unwinder[@]+"${unwinder[@]}"} ${atomics[@]+"${atomics[@]}"})

compile_codegen=("${codegen[@]}")
# LLVM 19 leaves short vector loops rolled at its default threshold.
# Set the budget only for the verified x86-64-v3 O3 pre-link pass.
byte_count=false
if [[ -n $verdict && $target == x86_64 && ${target_cpu:-$cpu} == x86-64-v3 && $opt == 3 && $lto == true ]]; then
  compile_codegen+=(-mllvm -unroll-threshold-aggressive=400)
  # Look for Filter::count on an iterator over single-byte slice elements.
  # This is only a cost hint. Renamed or absent specializations skip it.
  if [[ -z $target_features ]] &&
      LC_ALL=C grep -Eq '^define internal i64 @"core::iter::filtering::impl-Filter-I-P::count<NonNull,core::slice::iter::Iter<(Bool|Int\([UI]8\))>,' "$output.ll"; then
    byte_count=true
  fi
fi

# LLVM 19 can reduce a mask with vpsadbw instead of unpacking four
# bytes at a time. Its switch is module-wide and slows wider sums, so
# keep that object only if every vector reduction immediately follows
# a matching byte widening. Inspect bitcode without rewriting it.
packed_counts_only() {
  "$clang" --target="$triple" -O0 -S -emit-llvm -x ir "$output.o" -o - |
    LC_ALL=C awk '
      /call .*@llvm[.]vector[.]reduce[.]/ {
        if (!wide || !index($0, "@llvm.vector.reduce.add.v32i64(<32 x i64> " wide ")")) other = 1
        count++
      }
      { wide = / = zext (nneg )?<32 x i[18]> .* to <32 x i64>$/ ? $1 : "" }
      END { exit !(count && !other) }
    '
}

# The Cargo driver can request just the executable. Fingerprint the exact
# program and runtime inputs in link order without the staging paths. The
# driver traces resolve target-cpu=native and any Clang configuration files.
# Skip reuse if we cannot identify the tools (e.g. a wrapper script).
link_inputs() {
  local driver linker
  driver=$(command -v "$clang") || return 1
  linker=$("$clang" --target="$triple" -print-prog-name=ld.lld) || return 1
  linker=$(command -v "$linker") || return 1
  [[ -x $driver && -x $linker ]] || return 1
  sha256sum "$0" "$driver" "$linker" || return 1
  ldd "$driver" "$linker" | awk '$2 == "=>" && $3 ~ /^\// {print $3}' |
    LC_ALL=C sort -u | xargs -r -d '\n' stat -Lc '%n %d %i %s %y %z' || return 1
  "$clang" "${compile_codegen[@]}" -### -x ir -c - -o /dev/null </dev/null 2>&1 || return 1
  "$clang" "${codegen[@]}" -### "${link[@]}" /dev/null -o /dev/null 2>&1 || return 1
  sha256sum "$output.ll" "${objects[@]}" | cut -c1-64
}

# The two digests and the executable share one file so simultaneous writers
# cannot pair one build's key with another build's bytes. Check the copy too.
restore_link() {
  local key digest
  read -r -n 130 key digest || return 1
  [[ $key == "$input_key" && $digest =~ ^[0-9a-f]{64}$ ]] || return 1
  cat > "$output" && [[ $(sha256sum < "$output") == "$digest  -" ]] && chmod +x "$output"
}
save_link() (
  umask 077
  mkdir -p "${entry%/*}" || exit 1
  tmp=$(mktemp "$entry.XXXXXX") || exit 1
  trap 'rm -f "$tmp"' EXIT
  digest=$(sha256sum < "$output") || exit 1
  { printf '%s %s\n' "$input_key" "${digest%% *}" && cat "$output"; } > "$tmp" &&
    mv -fT "$tmp" "$entry"
)

entry=${MIR_LLVM_CACHE_FILE:-}
input_key=
if [[ $entry == */* && -z $verdict && $unwind == false && ! -e $output && ! -L $output ]] &&
    input_key=$(link_inputs 2>/dev/null | sha256sum | cut -c1-64); then
  if [[ -f $entry ]] && restore_link < "$entry"; then
    if [[ ${DANGER_LLVM_CACHE:-} == verbose ]]; then echo "danger: reused LLVM executable for $crate" >&2; fi
    exit 0
  fi
else
  input_key=
fi
if ! "$byte_count" ||
    ! "$clang" "${compile_codegen[@]}" -mllvm -prefer-inloop-reductions=true -c "$output.ll" -o "$output.o" ||
    ! packed_counts_only; then
  "$clang" "${compile_codegen[@]}" -c "$output.ll" -o "$output.o"
fi
"$clang" "${codegen[@]}" "${link[@]}" "$output.o" "${objects[@]}" -o "$output"
if [[ -n $input_key ]]; then save_link 2>/dev/null || :; fi
