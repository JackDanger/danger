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
dir=$(cd -- "${positional[0]}" && pwd -P) output=${positional[1]}
build_mode=debug
[ -n "$release" ] && build_mode=release

fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
rattle=${RATTLE:-$fork_root/rattle/rattle/build/rattle}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
bazel_library=${RATTLE_LIBRARY:-$sources/bazel-bin/library}
if [ -n "${MIR_LLVM:-}" ]; then
  mir_llvm=$MIR_LLVM
elif [ -x "$fork_root/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$fork_root/mir-llvm
elif [ -x "$sources/tools/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$sources/tools/mir-llvm
else
  mir_llvm=$fork_root/mir-llvm
fi
clang=${CLANG:-}
if [ -z "$clang" ]; then
  clang=clang-19
  for cand in clang-19 clang-20 clang-18 clang; do
    if command -v "$cand" > /dev/null 2>&1; then
      clang=$cand
      break
    fi
  done
fi
[ -x "$rattle" ] || { echo "no Rattle compiler at $rattle. Set RATTLE on the build host." >&2; exit 1; }
if [ "$backend" = llvm ] && [ -z "$check" ]; then
  command -v "$clang" > /dev/null || { echo "the llvm back end needs $clang and ld.lld on PATH; install clang-19 and lld-19, or set CLANG" >&2; exit 1; }
  [ -x "$mir_llvm/target/release/mir-llvm" ] || { echo "no mir-llvm at $mir_llvm/target/release/mir-llvm. Run scripts/build-toolchain.sh or set MIR_LLVM to the built tools/mir-llvm directory on the build host." >&2; exit 1; }
fi
panic_options=()
source "$(dirname -- "${BASH_SOURCE[0]}")/rattle-library.sh"

options=(${target_flags[@]+"${target_flags[@]}"})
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
    inputs=() optimize=()
    for i in "${!names[@]}"; do
      deps=core,std
      [ "${below[$i]}" = - ] || deps+=",${below[$i]}"
      inputs+=("${names[$i]}=${roots[$i]},$deps")
    done
    [ "$backend" = rattle-o3 ] && optimize=(-O3)
    "$rattle" build --unproved ${optimize[@]+"${optimize[@]}"} ${lib_flags[@]+"${lib_flags[@]}"} ${options[@]+"${options[@]}"} --crate-name "$program" --output "$output" \
      --library-crates "$crate_list" ${named[@]+"${named[@]}"} "${inputs[@]}" 2> >(quiet)
    exit 0
  } ;;
  llvm) ;;
  *) echo "$usage" >&2; exit 2 ;;
esac

out=$dir/out
mkdir -p "$out"
# Keep the random staging directory out of file!() and panic locations.
# Resolve host inputs first so the compiler sees stable units/... names.
case "$rattle" in /*) ;; *) rattle="$PWD/$rattle" ;; esac
case "$library" in /*) ;; *) library="$PWD/$library" ;; esac
compile_unit() (cd -- "$dir" && "$rattle" "$@")
library_interfaces=() library_mir=()
for crate in core std; do
  library_interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
done
for crate in "${crates[@]}"; do library_mir+=("$library/$crate/$crate.rtm"); done
mirs=()
for i in "${!names[@]}"; do
  name=${names[$i]} root=${roots[$i]#"$dir"/}
  interfaces=("${library_interfaces[@]}")
  if [ "${below[$i]}" != - ]; then
    IFS=, read -r -a deps <<< "${below[$i]}"
    for dep in "${deps[@]}"; do interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc"); done
  fi
  common=(--crate-name "$name" --library-crates "$crate_list" ${options[@]+"${options[@]}"} "${interfaces[@]}")
  compile_unit interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root"
  if [ -n "$check" ]; then
    compile_unit bodies "${common[@]}" --output "$out/$name.bodies" --export-output "$out/$name.rtg" "$root"
  else
    compile_unit mir "${common[@]}" --output "$out/$name.rtm" "$root"
    mirs+=("$out/$name.rtm")
  fi
done
if [ -n "$check" ]; then
  echo compiled > "$output"
  exit 0
fi
# Cargo needs only the executable from this unproved, disposable build.
# Keep the last link per program, mode and target. The compiler validates
# the actual link inputs, including the freshly emitted IR, before reuse.
entry=
if [[ ${DANGER_LLVM_CACHE:-on} != off && $program =~ ^[A-Za-z0-9_]+$ ]]; then
  entry=${DANGER_BUILD_DIR:-$HOME/.cache/danger/build}/llvm/$program-$build_mode-$target
fi
MIR_LLVM_CACHE_FILE=$entry MIR_LLVM=$mir_llvm/target/release/mir-llvm CLANG=$clang CPU=${target_cpu:-${CPU:-}} "$mir_llvm/compile.sh" --crate "$program" --target "$target" \
  --output "$output" "${library_mir[@]}" "${mirs[@]}"
