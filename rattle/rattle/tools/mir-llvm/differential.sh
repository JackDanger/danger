#!/bin/bash
# Modified by Jack Danger for Danger, 2026.
set -uo pipefail

usage="usage: differential.sh --rattle COMPILER --sources RATTLE_DIR [--library BAZEL_BIN_LIBRARY] --work DIR [--modes debug,release] PROGRAM...

Builds each program with every back end, in each mode, and compares each run's exit status, stdout and
stderr with Rattle's own unoptimized build in the same mode, leaving out the lines that timeout
and qemu add and the benchmarks' \"finished in\" timings. In release mode the program and its
library are built without debug assertions. An LLVM build that fails, or a run that differs, is a
failure. A program beside a file NAME.llvm_only, such as one with asm!, which only LLVM runs,
is compared on the x86-64 LLVM lanes alone, with that file as rustc's stdout and an exit status of 0. The llvm-x86-64 run builds for plain x86-64, which lacks v3's rounding and fma
instructions, so its program calls the runtime's libm. The llvm-no-alias run leaves noalias and
readonly off, so a run that differs only with them on points at an aliasing fault. AArch64 and RISC-V run under qemu when the host is another machine, and qemu runs
their threads with the host's stronger ordering, so those runs can't catch a missing barrier.

The interpreter has no runtime, so what a program prints as its stack or memory runs out is not compared there.
It runs with at most INTERPRETER_MEMORY KiB of address space (default 4 GiB), so a
program too large to interpret, such as a deep recursion, ends as \"(out of memory)\" and is skipped
instead of filling the machine.

With --identity-before MIR_LLVM, it also runs tests/ll_identity.sh with that tool as the build before
the change, so that a program with no unwind crate is checked to get byte-identical IR, and that
check's failures count."
rattle= sources= bazel_library= work= modes=debug,release identity_before= programs=()
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --library) bazel_library=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    --modes) modes=$2; shift 2 ;;
    --identity-before) identity_before=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) programs+=("$1"); shift ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] && [ ${#programs[@]} -gt 0 ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
backends=(rattle-dev rattle-o3 interpreter llvm-x86_64 llvm-x86-64 llvm-aarch64 llvm-riscv64 llvm-no-alias)
run_limit=${RUN_LIMIT:-120}

run() {
  local out=$1
  shift
  timeout "$run_limit" "$@" > "$out.out" 2> "$out.err"
  echo $?
}

interpreter_status() {
  case $(head -1 "$1") in
    "returned "*) sed 's/returned //' "$1" ;;
    "exited with status "*) sed 's/exited with status //' "$1" ;;
    "aborted: UserAbort") echo 132 ;;
    "aborted: "*) echo 133 ;;
    *) echo "($(head -1 "$1"))" ;;
  esac
}

digest_of() {
  [ -f "$1" ] && sha256sum < "$1" | cut -c1-12 || echo none
}

program_stderr_digest() {
  [ -f "$1" ] || { echo none; return; }
  grep -v -E -e '^timeout: the monitored command dumped core$' -e '^qemu: uncaught target signal' \
    -e ': finished in [0-9.]+[a-zµ]+$' "$1" | sha256sum | cut -c1-12
}

failures=0
printf '%-14s %-8s %-14s %-8s %-13s %-13s %s\n' program mode back-end status stdout stderr agrees
toolchain=$(
  {
    sha256sum < "$rattle" || exit 1
    if [[ -n $bazel_library && -f $bazel_library/std/std.rti ]]; then
      sha256sum < "$bazel_library/std/std.rti" || exit 1
    fi
    cd "$sources/library" || exit 1
    LC_ALL=C find . -type f \( -name '*.rt' -o -name '*.rs' \) -print0 |
      LC_ALL=C sort -z | xargs -0 sha256sum
  } | sha256sum | cut -c1-16
) || exit 1
for mode in ${modes//,/ }; do
  library=$work/library/$toolchain/$mode
  "$here/library.sh" --native --rattle "$rattle" --sources "$sources" --library "$bazel_library" --mode "$mode" \
    --output "$library" || { echo "no $mode library"; failures=$((failures + 1)); continue; }
  named=() interfaces=() library_mir=()
  for crate in "${crates[@]}"; do
    named+=("$crate=$library/$crate/$crate.rti")
    interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
    library_mir+=("$library/$crate/$crate.rtm")
  done

  for program in "${programs[@]}"; do
    name=$(basename "${program%.*}")
    dir=$work/$mode/$name
    mkdir -p "$dir"
    mode_options=()
    [ "$mode" = release ] && mode_options=(--no-debug-assertions "$name")
    if ! "$rattle" mir --crate-name "$name" --output "$dir/$name.rtm" --library-crates "$crate_list" \
      "${mode_options[@]}" "${interfaces[@]}" "$program" > "$dir/mir.build" 2>&1; then
      echo "$name $mode: no MIR"
      failures=$((failures + 1))
      continue
    fi

    declare -A status=()
    for level in dev o3; do
      optimize=()
      [ $level = o3 ] && optimize=(-O3)
      rm -f -- "$dir/$level.out" "$dir/$level.err"
      if "$rattle" build --unproved "${optimize[@]}" "${mode_options[@]}" --crate-name "$name" --output "$dir/$level" \
        --library-crates "$crate_list" "${named[@]}" "$name=$program,core,std" > "$dir/$level.build" 2>&1; then
        status[rattle-$level]=$(run "$dir/$level" "$dir/$level")
      else status[rattle-$level]=no-build; fi
    done
    rm -f -- "$dir/interpreter.end"
    if (ulimit -v "${INTERPRETER_MEMORY:-4194304}"; exec timeout "$run_limit" "$rattle" interpret --crate-name "$name" \
      --output "$dir/interpreter.end" "${library_mir[@]}" "$dir/$name.rtm") > "$dir/interpreter.out" 2> "$dir/interpreter.err"; then
      status[interpreter]=$(interpreter_status "$dir/interpreter.end")
    elif [ $? -eq 124 ]; then
      status[interpreter]="(timed out)"
    elif [ ! -s "$dir/interpreter.end" ]; then
      status[interpreter]="(out of memory)"
    else
      status[interpreter]=$(interpreter_status "$dir/interpreter.end" 2>/dev/null || echo none)
    fi
    for lane in x86_64 x86-64 aarch64 riscv64 no-alias; do
      target=$lane emit_options=()
      [ $lane = x86-64 ] && target=x86_64 emit_options=(--target-cpu x86-64)
      [ $lane = no-alias ] && target=x86_64 emit_options=(--no-alias-attributes)
      rm -f -- "$dir/llvm.$lane.out" "$dir/llvm.$lane.err"
      if "$here/compile.sh" --crate "$name" --target $target "${emit_options[@]}" --output "$dir/llvm.$lane" \
        "${library_mir[@]}" "$dir/$name.rtm" > "$dir/llvm.$lane.build" 2>&1; then
        if [ $target != x86_64 ] && [ "$(uname -m)" != $target ]; then
          status[llvm-$lane]=$(run "$dir/llvm.$lane" qemu-$target "$dir/llvm.$lane")
        else
          status[llvm-$lane]=$(run "$dir/llvm.$lane" "$dir/llvm.$lane")
        fi
      else status[llvm-$lane]=no-build; fi
    done

    declare -A stdout=() stderr=()
    for backend in "${backends[@]}"; do
      case $backend in
        rattle-*) base=$dir/${backend#rattle-} ;;
        interpreter) base=$dir/interpreter ;;
        llvm-*) base=$dir/llvm.${backend#llvm-} ;;
      esac
      stdout[$backend]=$(digest_of "$base.out")
      stderr[$backend]=$(program_stderr_digest "$base.err")
    done
    reference=rattle-dev expected=
    if [ -f "${program%.*}.llvm_only" ]; then
      reference=llvm-x86_64 expected=${program%.*}.llvm_only
      if [ "${status[llvm-x86_64]}" != 0 ] || [ "${stdout[llvm-x86_64]}" != "$(digest_of "$expected")" ]; then
        echo "$name $mode: llvm-x86_64 differs from $expected"
        failures=$((failures + 1))
      fi
    fi
    for backend in "${backends[@]}"; do
      agrees=yes
      case $expected:$backend in
        ?*:rattle-*|?*:interpreter|?*:llvm-aarch64|?*:llvm-riscv64) agrees=skipped ;;
      esac
      case $agrees:${status[$backend]} in
        skipped:*) ;;
        *:"(ran out of steps)"|*:"(timed out)"|*:"(out of memory)") agrees=skipped ;;
        *:no-build) [ $backend = $reference ] || agrees=NO ;;
        *)
          if [ "${status[$backend]}" != "${status[$reference]}" ] || [ "${stdout[$backend]}" != "${stdout[$reference]}" ]; then
            agrees=NO
          elif [ "${stderr[$backend]}" != "${stderr[$reference]}" ] && [ "$backend:${status[$backend]}" != interpreter:133 ]; then
            agrees=NO
          fi
          ;;
      esac
      case $backend:$agrees in llvm-*:NO) failures=$((failures + 1)) ;; esac
      printf '%-14s %-8s %-14s %-8s %-13s %-13s %s\n' "$name" "$mode" "$backend" "${status[$backend]}" \
        "${stdout[$backend]}" "${stderr[$backend]}" "$agrees"
    done
    unset status stdout stderr
  done
done
if [ -n "$identity_before" ]; then
  "$here/tests/ll_identity.sh" --rattle "$rattle" --sources "$sources" --work "$work/identity" \
    --before "$identity_before" || failures=$((failures + 1))
fi
echo "llvm failures: $failures"
[ $failures -eq 0 ]
