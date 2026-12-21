#!/bin/bash
set -uo pipefail

usage="usage: atomic_counts.sh --rattle COMPILER --sources RATTLE_DIR --work DIR [PROGRAM.rs...]

Builds each program for x86-64-v3 with mir-llvm and with rustc -O, runs both under callgrind, and
fails when the LLVM build executes more lock-prefixed instructions, xchg with memory or mfence than
rustc's does, or prints something else. It counts what runs, in every object the process loads,
rustc's libc included, because a static count follows inlining: mir-llvm's closed world copies one
lock into every caller, and a dynamically linked libc hides rustc's. Callgrind runs one thread at a
time, so a contended program executes the same atomics on every run. The programs default to the
atomic ones in tests/programs."
rattle= sources= work= programs=()
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    -*) echo "$usage" >&2; exit 2 ;;
    *) programs+=("$1"); shift ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")/..
if [ ${#programs[@]} -eq 0 ]; then
  for name in atomic_parity message_passing_two_writes mpmc seq_cst_local_fence store_buffering threads; do
    programs+=("$here/tests/programs/$name.rs")
  done
fi
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
library=$work/library/$(sha256sum < "$rattle" | cut -c1-16)
"$here/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode release \
  --output "$library" || { echo "no library"; exit 1; }
interfaces=() library_mir=()
for crate in "${crates[@]}"; do
  interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  library_mir+=("$library/$crate/$crate.rtm")
done

executed_atomics() {
  python3 -I - "$1" <<'PY'
import collections, re, subprocess, sys
names, costs, objects = {}, collections.Counter(), None
def named(text):
    match = re.match(r'\((\d+)\)\s*(.*)', text)
    if not match:
        return text
    if match.group(2):
        names[match.group(1)] = match.group(2)
    return names[match.group(1)]
object_name, skip = None, False
for line in open(sys.argv[1], errors='replace'):
    if line.startswith('ob='):
        object_name = named(line[3:].strip())
    elif line.startswith('cob='):
        named(line[4:].strip())
    elif line.startswith('calls='):
        skip = True
    elif line.startswith('0x'):
        if not skip:
            fields = line.split()
            costs[(object_name, int(fields[0], 16))] += int(fields[-1]) if len(fields) > 1 else 0
        skip = False
    else:
        skip = False
counts = collections.Counter()
for path in {name for name, _ in costs}:
    listing = subprocess.run(['llvm-objdump-19', '-d', '--no-show-raw-insn', path], capture_output=True, text=True).stdout
    for line in listing.splitlines():
        match = re.match(r'^\s+([0-9a-f]+):\t(\S+)(.*)$', line)
        if not match:
            continue
        mnemonic, rest = match.group(2), match.group(3)
        if mnemonic == 'lock':
            kind = 'lock'
        elif mnemonic.startswith('xchg') and '(' in rest:
            kind = 'xchg'
        elif mnemonic == 'mfence':
            kind = 'mfence'
        else:
            continue
        counts[kind] += costs.get((path, int(match.group(1), 16)), 0)
print(counts['lock'], counts['xchg'], counts['mfence'])
PY
}

failures=0
printf '%-28s %-6s %10s %10s %10s %s\n' program build lock xchg mfence output
for program in "${programs[@]}"; do
  name=$(basename "${program%.*}")
  dir=$work/$name
  mkdir -p "$dir"
  if ! "$rattle" mir --crate-name "$name" --output "$dir/$name.rtm" --library-crates "$crate_list" \
    --no-debug-assertions "$name" "${interfaces[@]}" "$program" > "$dir/mir.build" 2>&1; then
    echo "$name: no MIR"; failures=$((failures + 1)); continue
  fi
  "$here/compile.sh" --crate "$name" --target x86_64 --output "$dir/llvm" "${library_mir[@]}" "$dir/$name.rtm" \
    > "$dir/llvm.build" 2>&1 || { echo "$name: no LLVM build"; failures=$((failures + 1)); continue; }
  rustc -O -C target-cpu=x86-64-v3 --edition 2021 -o "$dir/rustc" "$program" > "$dir/rustc.build" 2>&1 \
    || { echo "$name: no rustc build"; failures=$((failures + 1)); continue; }
  declare -A counted=() printed=()
  for build in llvm rustc; do
    timeout 900 valgrind --tool=callgrind --dump-instr=yes --compress-strings=no --compress-pos=no \
      --callgrind-out-file="$dir/$build.callgrind" "$dir/$build" > "$dir/$build.out" 2> "$dir/$build.valgrind"
    counted[$build]=$(executed_atomics "$dir/$build.callgrind")
    printed[$build]=$(sha256sum < "$dir/$build.out" | cut -c1-12)
    printf '%-28s %-6s %10s %10s %10s %s\n' "$name" "$build" ${counted[$build]} "${printed[$build]}"
  done
  [ "${printed[llvm]}" = "${printed[rustc]}" ] || { echo "$name: the builds print different output"; failures=$((failures + 1)); }
  read -r llvm_lock llvm_xchg llvm_mfence <<< "${counted[llvm]}"
  read -r rustc_lock rustc_xchg rustc_mfence <<< "${counted[rustc]}"
  for kind in lock xchg mfence; do
    llvm_count=llvm_$kind rustc_count=rustc_$kind
    if [ "${!llvm_count}" -gt "${!rustc_count}" ]; then
      echo "$name: LLVM executes ${!llvm_count} $kind, rustc ${!rustc_count}"
      failures=$((failures + 1))
    fi
  done
  unset counted printed
done
echo "$failures failures"
[ "$failures" -eq 0 ]
