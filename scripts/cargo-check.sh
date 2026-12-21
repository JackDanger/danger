#!/usr/bin/env bash
set -euo pipefail

usage="usage: cargo-check.sh [--rust] [--fine] DIR [-- explorer options...]

Model-checks a Danger module inside a Cargo package that \`danger check\` prepared, with the
Rattle fork's MIR explorer, on the build host.
DIR holds:
  crates.tsv   a line for each crate, each after its dependencies: its name, its root relative to
               DIR, and its dependencies' names, comma-separated, or -. The last is the crate
               containing the Danger module whose __dg_model_main() is called from main().
  options.txt  the fork's options for every crate, one word a line; @DIR@ stands for DIR
  units/       the crates' sources, their procedural macros expanded
  RATTLE, RATTLE_SOURCES, RATTLE_LIBRARY, MIR_LLVM and MIR_CACHE as in cargo-build.sh"

fine= dir= extra=() model=(--danger-model)
while [ $# -gt 0 ]; do
  case $1 in
    --rust) model=(); shift ;;
    --fine) fine=1; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    --) shift; extra+=("$@"); break ;;
    *)
      if [ -z "$dir" ]; then
        dir=$1; shift
      else
        extra+=("$1"); shift
      fi ;;
  esac
done
[ -n "$dir" ] || { echo "$usage" >&2; exit 2; }

fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
rattle=${RATTLE:-$fork_root/rattle/rattle/build/rattle}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
bazel_library=${RATTLE_LIBRARY:-$sources/bazel-bin/library}
mir_llvm=${MIR_LLVM:-$fork_root/mir-llvm}
[ -x "$rattle" ] || { echo "no Rattle compiler at $rattle. Set RATTLE on the build host." >&2; exit 1; }

crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")

toolchain_inputs=("$rattle")
[ ! -e "$bazel_library/std/std.rti" ] || toolchain_inputs+=("$bazel_library/std/std.rti")
toolchain=$(cat "${toolchain_inputs[@]}" | sha256sum | cut -c1-16)
library=${MIR_CACHE:-$fork_root/mir}/$toolchain/debug

if [ -x "$mir_llvm/library.sh" ] && [ -e "$bazel_library/std/std.rti" ]; then
  "$mir_llvm/library.sh" --rattle "$rattle" --sources "$sources" --library "$bazel_library" --mode debug \
    --output "$library" 2>/dev/null || rm -rf "$library"
fi
if [ ! -s "$library/std/std.rtm" ]; then
  mkdir -p "$library"
  declare -A below_lib=([core]="" [os]="core" [access]="core os" [heap]="core access os" [global]="core" [alloc]="core global" [std]="core access alloc global heap os")
  for c in "${crates[@]}"; do
    mkdir -p "$library/$c"
    lib_ifaces=()
    for b in ${below_lib[$c]}; do
      lib_ifaces+=(--interface "$library/$b/$b.rti" --codegen-interface "$library/$b/$b.rtc")
    done
    lib_root="$sources/library/$c/src/lib.rt"
    "$rattle" interface --library-crates "$crate_list" --crate-name "$c" "${lib_ifaces[@]}" \
      --output "$library/$c/$c.rti" --codegen-output "$library/$c/$c.rtc" "$lib_root"
    "$rattle" mir --library-crates "$crate_list" --crate-name "$c" "${lib_ifaces[@]}" \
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
last=$((${#names[@]} - 1))
program=${names[$last]}

out=$dir/out
mkdir -p "$out"
library_interfaces=() library_mir=()
for crate in "${crates[@]}"; do
  library_interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  library_mir+=("$library/$crate/$crate.rtm")
done

mirs=()
for i in "${!names[@]}"; do
  name=${names[$i]} root=${roots[$i]}
  interfaces=("${library_interfaces[@]}")
  if [ "${below[$i]}" != - ]; then
    IFS=, read -r -a deps <<< "${below[$i]}"
    for dep in "${deps[@]}"; do interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc"); done
  fi
  common=(--crate-name "$name" --library-crates "$crate_list" "${options[@]}" "${interfaces[@]}")
  if [ "$i" -eq "$last" ]; then
    "$rattle" mir "${model[@]}" "${common[@]}" --output "$out/$name.rtm" "$root"
  else
    "$rattle" interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root"
    "$rattle" mir "${common[@]}" --output "$out/$name.rtm" "$root"
  fi
  mirs+=("$out/$name.rtm")
done

parsed_opts=()
defaults=()
has_max_states= no_liveness= no_heap=
forward=()
for arg in "${extra[@]}"; do
  case $arg in
    --no-liveness) no_liveness=1; continue ;;
    --max-states|--max-states=*) has_max_states=1 ;;
    --no-model-heap) no_heap=1 ;;
    --fine) fine= ;;
  esac
  forward+=("$arg")
done
if [ "${#model[@]}" -gt 0 ]; then
  "$rattle" interpret --explore --depth-first --max-states 64 --model-heap --crate-name "$program" --output "$out/$program.start" \
    "${library_mir[@]}" "${mirs[@]}" > "$out/$program.run" 2> "$out/$program.err" < /dev/null || true
  explore_opts=$(sed -n 's/^danger: explore //p' "$out/$program.run" "$out/$program.err" | head -1)
  if ! "$rattle" --help 2>&1 | grep -q -- --daemon; then
    explore_opts=$(printf '%s\\n' "$explore_opts" | sed -E 's/--daemon [^ ]+//g')
  fi
  if [ -n "$no_liveness" ]; then
    explore_opts=$(printf '%s\\n' "$explore_opts" | sed -E 's/--leads-to [^ ]+//g; s/--eventually-always [^ ]+//g')
  fi
  read -r -a parsed_opts <<< "$explore_opts"
fi
[ -n "$no_heap" ] || defaults+=(--model-heap)
[ -n "$has_max_states" ] || defaults+=(--max-states 200000)
[ -z "$fine" ] || defaults+=(--fine)

exec "$rattle" interpret --explore "${defaults[@]}" "${parsed_opts[@]}" "${forward[@]}" \
  --crate-name "$program" --output "$out/$program.end" "${library_mir[@]}" "${mirs[@]}" < /dev/null
