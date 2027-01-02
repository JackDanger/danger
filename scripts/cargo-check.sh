#!/usr/bin/env bash
set -euo pipefail

usage="usage: cargo-check.sh [--rust] [--fine] [--panic-unwind | --panic-unwind-all] [--target x86_64|aarch64] DIR [-- explorer options...]

Model-checks a Danger module inside a Cargo package that \`danger check\` prepared, with the
Rattle fork's MIR explorer, on the build host.
DIR holds:
  crates.tsv   a line for each crate, each after its dependencies: its name, its root relative to
               DIR, and its dependencies' names, comma-separated, or -. The last is the crate
               containing the Danger module whose __dg_model_main() is called from main().
  options.txt  the fork's options for every crate, one word a line; @DIR@ stands for DIR
  units/       the crates' sources, their procedural macros expanded
  RATTLE, RATTLE_SOURCES, RATTLE_LIBRARY, MIR_LLVM and MIR_CACHE as in cargo-build.sh"

fine= dir= target=x86_64 unwinds= unwinds_all= extra=() model=(--danger-model)
while [ $# -gt 0 ]; do
  case $1 in
    --rust) model=(); shift ;;
    --fine) fine=1; shift ;;
    --panic-unwind) unwinds=1; shift ;;
    --panic-unwind-all) unwinds=1 unwinds_all=1; shift ;;
    --target)
      [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }
      target=$2; shift 2 ;;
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
if [ -n "${MIR_LLVM:-}" ]; then
  mir_llvm=$MIR_LLVM
elif [ -x "$fork_root/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$fork_root/mir-llvm
elif [ -x "$sources/tools/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$sources/tools/mir-llvm
else
  mir_llvm=$fork_root/mir-llvm
fi
[ -x "$rattle" ] || { echo "no Rattle compiler at $rattle. Set RATTLE on the build host." >&2; exit 1; }

panic_options=()
[ -z "$unwinds" ] || panic_options=(--panic unwind)
build_mode=debug
backend=
danger_model=${model[*]+"${model[*]}"}
source "$(dirname -- "${BASH_SOURCE[0]}")/rattle-library.sh"

options=(${target_flags[@]+"${target_flags[@]}"} ${panic_options[@]+"${panic_options[@]}"})
while IFS= read -r word; do [ -z "$word" ] || options+=("${word//@DIR@/$dir}"); done < "$dir/options.txt"
names=() roots=() below=()
while IFS=$'\t' read -r name root deps; do
  names+=("$name"); roots+=("$dir/$root"); below+=("$deps")
done < "$dir/crates.tsv"
[ ${#names[@]} -gt 0 ] || { echo "$dir/crates.tsv lists no crate" >&2; exit 2; }
if [ -n "$unwinds_all" ]; then
  for root in "${roots[@]}"; do
    python3 -I - "$root" <<'PY'
import sys
path = sys.argv[1]
raw = open(path, "rb").read()
bom = b"\xef\xbb\xbf" if raw.startswith(b"\xef\xbb\xbf") else b""
text = raw[len(bom):].decode("utf-8", errors="surrogateescape")
if "#![panic(unwind)]" in text:
    sys.exit(0)
shebang_end = 0
if text.startswith("#!") and not text[2:].lstrip().startswith("["):
    nl = text.find("\n")
    shebang_end = len(text) if nl == -1 else nl + 1
if shebang_end:
    sep = "" if text[shebang_end - 1] == "\n" else "\n"
    out = bom + (text[:shebang_end] + sep + "#![panic(unwind)] " + text[shebang_end:]).encode("utf-8", errors="surrogateescape")
else:
    out = bom + ("#![panic(unwind)] " + text).encode("utf-8", errors="surrogateescape")
open(path, "wb").write(out)
PY
  done
fi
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
  common=(--crate-name "$name" --library-crates "$crate_list" ${options[@]+"${options[@]}"} "${interfaces[@]}")
  if [ "$i" -eq "$last" ]; then
    "$rattle" mir ${model[@]+"${model[@]}"} "${common[@]}" --output "$out/$name.rtm" "$root"
  else
    "$rattle" interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root"
    "$rattle" mir "${common[@]}" --output "$out/$name.rtm" "$root"
  fi
  mirs+=("$out/$name.rtm")
done

parsed_opts=()
defaults=()
no_liveness= no_heap=
forward=()
for arg in ${extra[@]+"${extra[@]}"}; do
  case $arg in
    --no-liveness) no_liveness=1; continue ;;
    --no-model-heap|--model-heap) no_heap=1 ;;
    --fine) fine= ;;
  esac
  forward+=("$arg")
done
if [ "${#model[@]}" -gt 0 ]; then
  "$rattle" interpret --explore ${panic_options[@]+"${panic_options[@]}"} --replay 0 --model-heap --crate-name "$program" --output "$out/$program.start" \
    "${library_mir[@]}" "${mirs[@]}" > "$out/$program.run" 2> "$out/$program.err" < /dev/null || true
  explore_opts=$(danger_model_options "$out/$program.run" "$out/$program.err")
  if [[ $rattle_help != *--daemon* ]]; then
    explore_opts=$(printf '%s\n' "$explore_opts" | sed -E 's/--daemon [^ ]+//g')
  fi
  if [ -n "$no_liveness" ]; then
    explore_opts=$(printf '%s\n' "$explore_opts" | sed -E 's/--leads-to [^ ]+//g; s/--eventually-always [^ ]+//g')
  fi
  read -r -a parsed_opts <<< "$explore_opts"
fi
[[ -n $no_heap || $rattle_help != *--model-heap* ]] || defaults+=(--model-heap)
[ -z "$fine" ] || defaults+=(--fine)

exec "$rattle" interpret --explore ${panic_options[@]+"${panic_options[@]}"} ${defaults[@]+"${defaults[@]}"} ${parsed_opts[@]+"${parsed_opts[@]}"} ${forward[@]+"${forward[@]}"} \
  --crate-name "$program" --output "$out/$program.end" "${library_mir[@]}" "${mirs[@]}" < /dev/null
