#!/usr/bin/env bash
set -euo pipefail

usage="usage: cargo-build.sh --backend rattle|rattle-o3|llvm [--target x86_64|aarch64] [--release] [--target-cpu NAME] [--check] DIR OUTPUT

Builds a Cargo package that \`danger build\` prepared, with the Rattle fork, on the build host.
DIR holds:
  crates.tsv   a line for each crate, each after its dependencies: its name, its root relative to
               DIR, and its dependencies' names, comma-separated, or -. The last is the program.
  options.txt  the fork's options for every crate, one word a line; @DIR@ stands for DIR
  units/       the crates' sources, their procedural macros expanded
With --release, the crates and the standard library are built without debug assertions. With
--check, each crate is compiled through its bodies, nothing is linked, and OUTPUT says compiled.
  RATTLE, RATTLE_SOURCES, RATTLE_LIBRARY, MIR_LLVM and MIR_CACHE as in rattle-build.sh"

backend= target=x86_64 release= target_cpu= check= positional=()
while [ $# -gt 0 ]; do
  case $1 in
    --backend) backend=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --release) release=1; shift ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    --check) check=1; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -eq 2 ] && [ -n "$backend" ] || { echo "$usage" >&2; exit 2; }
dir=${positional[0]} output=${positional[1]}
build_mode=debug
[ -n "$release" ] && build_mode=release

fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
rattle=${RATTLE:-$fork_root/rattle/rattle/build/rattle}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
bazel_library=${RATTLE_LIBRARY:-$sources/bazel-bin/library}
mir_llvm=${MIR_LLVM:-$fork_root/mir-llvm}
[ -x "$rattle" ] || { echo "no Rattle compiler at $rattle: install the toolchain with install.sh, or set RATTLE" >&2; exit 1; }
if [ "$backend" = llvm ]; then
  command -v "${CLANG:-clang-19}" > /dev/null || { echo "the llvm back end needs ${CLANG:-clang-19} and ld.lld on PATH; install clang-19 and lld-19, or set CLANG" >&2; exit 1; }
  [ -x "$mir_llvm/target/release/mir-llvm" ] || { echo "no mir-llvm at $mir_llvm/target/release/mir-llvm: install the toolchain with install.sh, or set MIR_LLVM" >&2; exit 1; }
fi
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")

toolchain_inputs=("$rattle")
[ ! -e "$bazel_library/std/std.rti" ] || toolchain_inputs+=("$bazel_library/std/std.rti")
toolchain=$(cat "${toolchain_inputs[@]}" | sha256sum | cut -c1-16)
library=${MIR_CACHE:-$fork_root/mir}/$toolchain/$build_mode
if [ -x "$mir_llvm/library.sh" ] && [ -e "$bazel_library/std/std.rti" ]; then
  "$mir_llvm/library.sh" --rattle "$rattle" --sources "$sources" --library "$bazel_library" --mode "$build_mode" \
    --output "$library" 2>/dev/null || rm -rf "$library"
fi
if [ ! -s "$library/std/std.rtm" ]; then
  mkdir -p "$library"
  declare -A below_lib=([core]="" [os]="core" [access]="core os" [heap]="core access os" [global]="core" [alloc]="core global" [std]="core access alloc global heap os")
  lib_release=()
  [ -z "$release" ] || lib_release=(--no-debug-assertions)
  for c in "${crates[@]}"; do
    mkdir -p "$library/$c"
    lib_ifaces=()
    for b in ${below_lib[$c]}; do
      lib_ifaces+=(--interface "$library/$b/$b.rti" --codegen-interface "$library/$b/$b.rtc")
    done
    lib_flags=()
    [ -z "$release" ] || lib_flags=(--no-debug-assertions "$c")
    lib_root="$sources/library/$c/src/lib.rt"
    "$rattle" interface --library-crates "$crate_list" --crate-name "$c" "${lib_flags[@]}" "${lib_ifaces[@]}" \
      --output "$library/$c/$c.rti" --codegen-output "$library/$c/$c.rtc" "$lib_root"
    "$rattle" mir --library-crates "$crate_list" --crate-name "$c" "${lib_flags[@]}" "${lib_ifaces[@]}" \
      --output "$library/$c/$c.rtm" "$lib_root"
  done
fi

options=()
while IFS= read -r word; do [ -z "$word" ] || options+=("${word//@DIR@/$dir}"); done < "$dir/options.txt"
names=() roots=() below=()
while IFS=$'\t' read -r name root deps; do
  names+=("$name"); roots+=("$dir/$root"); below+=("$deps")
done < "$dir/crates.tsv"
[ ${#names[@]} -gt 0 ] || { echo "$dir/crates.tsv lists no crate" >&2; exit 2; }
program=${names[${#names[@]}-1]}
quiet() { grep -v '^note: this build checks no proof' >&2 || true; }

case $backend in
  rattle|rattle-o3) [ -n "$check" ] || {
    [ -z "$target_cpu" ] || { echo "--target-cpu is for the llvm back end" >&2; exit 2; }
    named=() inputs=() optimize=()
    for crate in "${crates[@]}"; do named+=("$crate=$library/$crate/$crate.rti"); done
    for i in "${!names[@]}"; do
      deps=core,std
      [ "${below[$i]}" = - ] || deps+=",${below[$i]}"
      inputs+=("${names[$i]}=${roots[$i]},$deps")
    done
    [ "$backend" = rattle-o3 ] && optimize=(-O3)
    "$rattle" build --unproved "${optimize[@]}" "${options[@]}" --crate-name "$program" --output "$output" \
      --library-crates "$crate_list" "${named[@]}" "${inputs[@]}" 2> >(quiet)
    exit 0
  } ;;
  llvm) ;;
  *) echo "$usage" >&2; exit 2 ;;
esac

out=$dir/out
mkdir -p "$out"
library_interfaces=() library_mir=()
for crate in core std; do
  library_interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
done
for crate in "${crates[@]}"; do library_mir+=("$library/$crate/$crate.rtm"); done
mirs=()
for i in "${!names[@]}"; do
  name=${names[$i]} root=${roots[$i]}
  interfaces=("${library_interfaces[@]}")
  if [ "${below[$i]}" != - ]; then
    IFS=, read -r -a deps <<< "${below[$i]}"
    for dep in "${deps[@]}"; do interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc"); done
  fi
  common=(--crate-name "$name" --library-crates "$crate_list" "${options[@]}" "${interfaces[@]}")
  "$rattle" interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root"
  if [ -n "$check" ]; then
    "$rattle" bodies "${common[@]}" --output "$out/$name.bodies" --export-output "$out/$name.rtg" "$root"
  else
    "$rattle" mir "${common[@]}" --output "$out/$name.rtm" "$root"
    mirs+=("$out/$name.rtm")
  fi
done
if [ -n "$check" ]; then
  echo compiled > "$output"
  exit 0
fi
MIR_LLVM=$mir_llvm/target/release/mir-llvm CPU=${target_cpu:-${CPU:-}} "$mir_llvm/compile.sh" --crate "$program" --target "$target" \
  --output "$output" "${library_mir[@]}" "${mirs[@]}"
