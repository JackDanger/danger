#!/bin/bash
set -uo pipefail

usage="usage: mixing.sh --rattle COMPILER --sources RATTLE_DIR --work DIR [--targets x86_64,aarch64] [CASE...]

Runs each case of tests/unwind/mixing/, a crate main.rs that calls a crate other.rs, one of them
#![panic(unwind)] and the other not, as Danger's docs/unwinding.md section 5 says it exits: the first
line of the case's expected file is the exit status and the rest is stdout. Then it builds the
same case with the attribute removed and --panic abort, and compares the disassembly of each
function of the abort crate in the two builds, with call targets and instance numbers left out and
the pads' calls of rattle_user_abort dropped; a function that differs is listed, and fails the case.
AArch64 runs under qemu when the host is not AArch64."
rattle= sources= work= targets=x86_64,aarch64 cases=()
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    --targets) targets=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) cases+=("$1"); shift ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")
tools=$here/../..
[ ${#cases[@]} -gt 0 ] || for dir in "$here"/mixing/*/; do cases+=("$(basename "$dir")"); done
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
run_limit=${RUN_LIMIT:-120}
objdump=${OBJDUMP:-llvm-objdump-19}
toolchain=$(sha256sum < "$rattle" | cut -c1-16)

library_for() {
  local panic=$1 output=$work/library/$toolchain/$1
  local options=()
  [ "$panic" = unwind ] && options=(--panic unwind)
  "$tools/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode debug "${options[@]}" \
    --output "$output" >&2 || return 1
  echo "$output"
}

build() {
  local case=$1 flavor=$2 target=$3 dir=$work/$1/$2
  local library panic_options=() emit_options=()
  mkdir -p "$dir"
  if [ "$flavor" = mixed ]; then
    library=$(library_for unwind) || return 1
    panic_options=(--panic unwind)
    emit_options=(--unwind)
    cp -- "$here/mixing/$case/main.rs" "$here/mixing/$case/other.rs" "$dir/"
  else
    library=$(library_for abort) || return 1
    sed 's/^#!\[panic(unwind)\]$//' "$here/mixing/$case/main.rs" > "$dir/main.rs"
    sed 's/^#!\[panic(unwind)\]$//' "$here/mixing/$case/other.rs" > "$dir/other.rs"
  fi
  local interfaces=() library_mir=()
  for crate in "${crates[@]}"; do
    interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
    library_mir+=("$library/$crate/$crate.rtm")
  done
  "$rattle" interface --crate-name other --library-crates "$crate_list" "${panic_options[@]}" "${interfaces[@]}" \
    --codegen-output "$dir/other.rtc" --output "$dir/other.rti" "$dir/other.rs" > "$dir/build.log" 2>&1 || return 1
  "$rattle" mir --crate-name other --library-crates "$crate_list" "${panic_options[@]}" "${interfaces[@]}" \
    --output "$dir/other.rtm" "$dir/other.rs" >> "$dir/build.log" 2>&1 || return 1
  "$rattle" mir --crate-name main --library-crates "$crate_list" "${panic_options[@]}" "${interfaces[@]}" \
    --interface "$dir/other.rti" --codegen-interface "$dir/other.rtc" \
    --output "$dir/main.rtm" "$dir/main.rs" >> "$dir/build.log" 2>&1 || return 1
  "$tools/compile.sh" "${emit_options[@]}" --crate main --target "$target" --output "$dir/main.$target" \
    "${library_mir[@]}" "$dir/other.rtm" "$dir/main.rtm" >> "$dir/build.log" 2>&1
}

abort_crate() {
  if grep -qx '#!\[panic(unwind)\]' "$here/mixing/$1/other.rs"; then echo main; else echo other; fi
}

disassembly() {
  local object=$1 crate=$2
  "$objdump" -d --no-show-raw-insn --no-leading-addr --symbolize-operands "$object" \
    | awk -v crate="$crate" '
        /^<.*>:$/ { name = substr($0, 2, length($0) - 3); sub(/#[0-9]+$/, "", name); keep = index(name, crate "::") == 1; if (keep) print "== " name; next }
        keep && /rattle_user_abort/ { next }
        keep && NF { gsub(/<[^>]*>/, "<>"); gsub(/0x[0-9a-f]+/, "0x"); print }'
}

failures=0
printf '%-30s %-8s %-8s %-8s %s\n' case target status expected agrees
for case in "${cases[@]}"; do
  expected_status=$(head -n 1 "$here/mixing/$case/expected")
  mkdir -p "$work"
  tail -n +2 "$here/mixing/$case/expected" > "$work/$case.expected.out"
  for target in ${targets//,/ }; do
    status=no-build agrees=NO
    if build "$case" mixed "$target"; then
      emulator=()
      [ "$target" = aarch64 ] && [ "$(uname -m)" != aarch64 ] && emulator=(qemu-aarch64)
      base=$work/$case/mixed/main.$target
      timeout "$run_limit" "${emulator[@]}" "$base" > "$base.out" 2> "$base.err"
      status=$?
      [ "$status" = "$expected_status" ] && cmp -s "$base.out" "$work/$case.expected.out" && agrees=yes
    fi
    if [ "$agrees" = yes ] && build "$case" abort "$target"; then
      crate=$(abort_crate "$case")
      disassembly "$work/$case/mixed/main.$target.o" "$crate" > "$work/$case/mixed/$target.s"
      disassembly "$work/$case/abort/main.$target.o" "$crate" > "$work/$case/abort/$target.s"
      if ! diff -q "$work/$case/mixed/$target.s" "$work/$case/abort/$target.s" > /dev/null; then
        agrees=code
        diff "$work/$case/abort/$target.s" "$work/$case/mixed/$target.s" | grep -o '^[<>] == .*' | sort -u | head -20
      fi
    fi
    [ "$agrees" = yes ] || failures=$((failures + 1))
    printf '%-30s %-8s %-8s %-8s %s\n' "$case" "$target" "$status" "$expected_status" "$agrees"
  done
done
echo "$failures failures"
[ "$failures" -eq 0 ]
