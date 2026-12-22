#!/bin/bash
set -uo pipefail

usage="usage: unwind_differential.sh --rattle COMPILER --sources RATTLE_DIR --work DIR [--targets x86_64,aarch64] PROGRAM...

Builds each #![panic(unwind)] program with the LLVM back end and --panic unwind, runs it, and
compares its exit status, stdout and stderr with rustc's build of the same source without that
line blanked, with rustc's \"thread 'NAME' (ID) panicked at\" written as Rattle's \"panicked at\" and its blank
lines left out. Only the
LLVM back end runs such a program, so rustc is the reference. A program with a .status file beside
it, such as a .rt program, which rustc can't build, or a .rs one whose panic meets a barrier where
rustc's would unwind, is one that must not unwind: its reference is that exit status, an empty
stdout, and its own stderr. A program with a .refused file beside it must be refused by rattle mir, with
that file's line in what it prints. The standard library is
built once, with --panic unwind, under DIR. AArch64 runs under qemu when the host is not AArch64.
Then it runs tests/unwind/mixing.sh, the crates that mix the two modes, and tests/unwind/erase.sh,
the erasure test over the library, with the same compiler, sources and targets; a failure of
either counts as one."
rattle= sources= work= targets=x86_64,aarch64 programs=()
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    --targets) targets=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) programs+=("$1"); shift ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] && [ ${#programs[@]} -gt 0 ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
run_limit=${RUN_LIMIT:-120}
toolchain=$(sha256sum < "$rattle" | cut -c1-16)
library=$work/library/$toolchain/unwind
"$here/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode debug --panic unwind \
  --output "$library" || { echo "no unwind library"; exit 1; }
interfaces=() library_mir=()
for crate in "${crates[@]}"; do
  interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  library_mir+=("$library/$crate/$crate.rtm")
done

digest() {
  grep -v -E -e '^timeout: the monitored command dumped core$' -e '^qemu: uncaught target signal' "$1" \
    | sha256sum | cut -c1-12
}

failures=0
printf '%-20s %-10s %-8s %-13s %-13s %s\n' program target status stdout stderr agrees
for program in "${programs[@]}"; do
  name=$(basename "${program%.*}")
  dir=$work/$name
  mkdir -p "$dir"
  if [ -f "${program%.*}.refused" ]; then
    if "$rattle" mir --panic unwind --crate-name "$name" --output "$dir/$name.rtm" --library-crates "$crate_list" \
      "${interfaces[@]}" "$program" > "$dir/mir.build" 2>&1 || ! grep -qF -f "${program%.*}.refused" "$dir/mir.build"; then
      echo "$name: not refused as ${program%.*}.refused says"
      failures=$((failures + 1))
    else
      printf '%-20s %-10s %-8s %-13s %-13s %s\n' "$name" rattle refused - - yes
    fi
    continue
  fi
  aborts=no
  [ -f "${program%.*}.status" ] && aborts=yes
  if [ $aborts = yes ]; then
    reference_status=$(cat "${program%.*}.status")
    : > "$dir/rustc.out"
    : > "$dir/rustc.err"
  else
    sed 's/^#!\[panic(unwind)\]$//' "$program" > "$dir/rustc.rs"
    if ! rustc -O --edition 2021 -o "$dir/rustc" "$dir/rustc.rs" > "$dir/rustc.build" 2>&1; then
      echo "$name: rustc refuses it"
      failures=$((failures + 1))
      continue
    fi
    timeout "$run_limit" "$dir/rustc" > "$dir/rustc.out" 2> "$dir/rustc.err"
    reference_status=$?
  fi
  [ $aborts = yes ] || sed -i -E -e "s|$dir/rustc.rs|$program|" -e "s/^thread '[^']*'( \([0-9]+\))? panicked at /panicked at /" \
    -e '/^note: run with `RUST_BACKTRACE/d' -e '/^$/d' "$dir/rustc.err"
  if ! "$rattle" mir --panic unwind --crate-name "$name" --output "$dir/$name.rtm" --library-crates "$crate_list" \
    "${interfaces[@]}" "$program" > "$dir/mir.build" 2>&1; then
    echo "$name: no MIR"
    failures=$((failures + 1))
    continue
  fi
  printf '%-20s %-10s %-8s %-13s %-13s %s\n' "$name" rustc "$reference_status" "$(digest "$dir/rustc.out")" \
    "$(digest "$dir/rustc.err")" reference
  for target in ${targets//,/ }; do
    base=$dir/llvm.$target
    status=no-build
    if "$here/compile.sh" --unwind --crate "$name" --target "$target" --output "$base" "${library_mir[@]}" \
      "$dir/$name.rtm" > "$base.build" 2>&1; then
      emulator=()
      [ "$target" = aarch64 ] && [ "$(uname -m)" != aarch64 ] && emulator=(qemu-aarch64)
      timeout "$run_limit" "${emulator[@]}" "$base" > "$base.out" 2> "$base.err"
      status=$?
    fi
    agrees=yes
    [ $aborts = yes ] && [ "$target" = "${targets%%,*}" ] && cp -- "$base.err" "$dir/rustc.err"
    if [ "$status" != "$reference_status" ] || ! cmp -s "$base.out" "$dir/rustc.out" \
      || [ "$(digest "$base.err")" != "$(digest "$dir/rustc.err")" ]; then
      agrees=NO
      failures=$((failures + 1))
    fi
    printf '%-20s %-10s %-8s %-13s %-13s %s\n' "$name" "$target" "$status" "$(digest "$base.out" 2>/dev/null)" \
      "$(digest "$base.err" 2>/dev/null)" "$agrees"
  done
done
"$here/tests/unwind/mixing.sh" --rattle "$rattle" --sources "$sources" --work "$work/mixing" --targets "$targets" \
  || failures=$((failures + 1))
"$here/tests/unwind/erase.sh" --rattle "$rattle" --sources "$sources" --work "$work/erase" || failures=$((failures + 1))
echo "$failures failures"
[ "$failures" -eq 0 ]
