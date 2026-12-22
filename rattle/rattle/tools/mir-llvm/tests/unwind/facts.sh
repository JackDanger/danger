#!/bin/bash
set -uo pipefail

usage="usage: facts.sh [--work DIRECTORY] [--rounds N] [--targets x86_64,aarch64] [--rattle-build SCRIPT]

Runs the outside facts that docs/unwinding.md (in the Danger repository) rests on, with llc-19,
opt-19, ld.lld and llvm-readelf, on each target: x86_64 natively and aarch64 under qemu-aarch64.
It prints PASS or FAIL for each fact and exits non-zero if any fails. --rounds is how many panics
each of the 16 threads raises and catches (default 1000000). With --rattle-build, Danger's
scripts/rattle-build.sh, it also checks what the fork's compiler accepts and refuses."
work= rounds=1000000 targets=x86_64,aarch64 rattle_build=
while [ $# -gt 0 ]; do
  case $1 in
    --work) work=$2; shift 2 ;;
    --rounds) rounds=$2; shift 2 ;;
    --targets) targets=$2; shift 2 ;;
    --rattle-build) rattle_build=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
here=$(dirname "$(realpath "$0")")
fixtures=$here/facts
runtime=$(realpath "$here/../../runtime")
[ -n "$work" ] || work=$(mktemp -d)
mkdir -p "$work"
failures=0

report() {
  local name=$1 outcome=$2
  if [ "$outcome" = 0 ]; then
    echo "PASS $name"
  else
    echo "FAIL $name"
    failures=$((failures + 1))
  fi
}

check() {
  local name=$1
  shift
  "$@" > "$work/last.log" 2>&1
  local outcome=$?
  report "$name" $outcome
  [ $outcome = 0 ] || sed 's/^/  /' "$work/last.log" | tail -n 20
}

assembly() {
  llc-19 -O2 -mtriple="$1-unknown-linux-gnu" "$fixtures/$2.ll" -o "$work/$2.$1.s"
}

lsda_without_pads() {
  local target=$1
  llc-19 -O2 -mtriple="$target-unknown-linux-gnu" -filetype=obj "$fixtures/no_pad.ll" -o "$work/no_pad.$target.o" || return 1
  grep -q 'augmentation: zPLR' <(llvm-readelf-19 --unwind "$work/no_pad.$target.o") || { echo "no personality and LSDA in the CIE"; return 1; }
  assembly "$target" no_pad || return 1
  grep -q 'has no landing pad' "$work/no_pad.$target.s" || { echo "the call has no call-site entry"; return 1; }
  opt-19 -mtriple="$target-unknown-linux-gnu" -O3 -S "$fixtures/no_pad.ll" -o "$work/no_pad.$target.opt.ll" || return 1
  grep -q 'personality ptr @rattle_personality' "$work/no_pad.$target.opt.ll" || { echo "-O3 dropped the personality"; return 1; }
  llc-19 -O2 -mtriple="$target-unknown-linux-gnu" "$work/no_pad.$target.opt.ll" -o "$work/no_pad.$target.opt.s" || return 1
  grep -q 'has no landing pad' "$work/no_pad.$target.opt.s" || { echo "after -O3 the call has no call-site entry"; return 1; }
}

clause_signs() {
  local target=$1
  assembly "$target" clauses || return 1
  grep -q 'Catch TypeInfo 1' "$work/clauses.$target.s" || { echo "catch ptr null is not a positive filter"; return 1; }
  grep -q 'Filter TypeInfo -1' "$work/clauses.$target.s" || { echo "an empty filter is not a negative filter"; return 1; }
}

inlined_barrier_stays_first() {
  local target=$1
  opt-19 -mtriple="$target-unknown-linux-gnu" -O3 -S "$fixtures/inline.ll" -o "$work/inline.$target.opt.ll" || return 1
  grep -q '^  invoke void @g()' "$work/inline.$target.opt.ll" || { echo "the barrier invoke became a call"; return 1; }
  llc-19 -O2 -mtriple="$target-unknown-linux-gnu" "$work/inline.$target.opt.ll" -o "$work/inline.$target.s" || return 1
  awk '/>> Call Site 1 <</ { site = 1 } site && /On action:/ { print; exit }' "$work/inline.$target.s" | grep -q 'On action: 1' \
    || { echo "the inlined call site does not start at action 1"; return 1; }
  awk '/>> Action Record 1 <</ { getline; print; exit }' "$work/inline.$target.s" | grep -q 'Filter TypeInfo -1' \
    || { echo "action 1 is not the filter"; return 1; }
}

pass_through_site_in_function_with_pads() {
  local target=$1
  assembly "$target" clauses || return 1
  grep -q 'has no landing pad' "$work/clauses.$target.s"
}

libunwind_needs_only() {
  local target=$1 built=$work/unwinder.$target
  bash "$runtime/unwinder.sh" --target "$target" --output "$built" || return 1
  llvm-nm-19 --defined-only "$built/libunwind.a" | awk 'NF == 3 { print $3 }' | sort -u > "$built/defined"
  llvm-nm-19 -u "$built/libunwind.a" | grep -v ':$' | awk '{ print $NF }' | sort -u > "$built/used"
  comm -23 "$built/used" "$built/defined" > "$built/needs"
  echo "libunwind needs: $(paste -sd ' ' "$built/needs")"
  local allowed="abort dl_iterate_phdr dlsym fflush fprintf memcpy memmove memset pthread_rwlock_rdlock pthread_rwlock_unlock pthread_rwlock_wrlock stderr strlen syscall __errno_location"
  local unexpected
  unexpected=$(comm -23 "$built/needs" <(printf '%s\n' $allowed | sort -u))
  [ -z "$unexpected" ] || { echo "beyond what unwind.c defines: $unexpected"; return 1; }
  llvm-nm-19 --defined-only "$built/unwind.o" | awk 'NF == 3 { print $3 }' | sort -u > "$built/given"
  local missing
  missing=$(comm -23 "$built/needs" <(sort -u "$built/given" <(printf '%s\n' memcpy memmove memset strlen)))
  [ -z "$missing" ] || { echo "neither unwind.c nor runtime.c defines: $missing"; return 1; }
}

link_harness() {
  local target=$1 case=$2 name=$3 built=$work/unwinder.$1 optimized=${4:-}
  local triple=$target-unknown-linux-gnu cpu=x86-64-v3
  [ "$target" = aarch64 ] && cpu=armv8-a
  local flags=(--target=$triple -march=$cpu -O2 -ffreestanding -fno-builtin -fno-stack-protector -fno-pic -funwind-tables)
  clang-19 "${flags[@]}" -c "$runtime/runtime.c" -o "$work/runtime.$target.o" || return 1
  clang-19 "${flags[@]}" -DCASE="$case" -DROUNDS="$rounds" -c "$fixtures/facts.c" -o "$work/facts.$name.o" || return 1
  local harness=$fixtures/harness.ll object=$work/harness.$target.o
  if [ -n "$optimized" ]; then
    sed 's/ noinline / /' "$fixtures/harness.ll" > "$work/harness.inlinable.ll"
    opt-19 -mtriple="$triple" -O3 "$work/harness.inlinable.ll" -o "$work/harness.$target.opt.bc" || return 1
    harness=$work/harness.$target.opt.bc object=$work/harness.$target.opt.o
  fi
  llc-19 -O2 -mtriple="$triple" -filetype=obj "$harness" -o "$object" || return 1
  clang-19 --target="$triple" -static -nostdlib -fuse-ld=lld -Wl,--eh-frame-hdr "$object" \
    "$work/facts.$name.o" "$work/runtime.$target.o" "$built/unwind.o" "$built/libunwind.a" -o "$work/$name"
}

emulator() {
  [ "$1" = aarch64 ] && echo qemu-aarch64
}

static_image_has_its_headers() {
  local target=$1 binary=$work/basic.$1
  link_harness "$target" 0 "basic.$target" || return 1
  grep -q GNU_EH_FRAME <(llvm-readelf-19 -l "$binary") || { echo "no PT_GNU_EH_FRAME"; return 1; }
  grep -q ' __ehdr_start$' <(llvm-nm-19 "$binary") || { echo "no __ehdr_start"; return 1; }
}

links_without_malloc() {
  local binary=$work/basic.$1
  [ -x "$binary" ] || return 1
  local undefined
  undefined=$(llvm-nm-19 -u "$binary")
  [ -z "$undefined" ] || { echo "undefined: $undefined"; return 1; }
  ! grep -q -w malloc <(llvm-nm-19 "$binary") || { echo "malloc is linked"; return 1; }
}

raise_cleanup_catch() {
  local target=$1 binary=$work/basic.$1
  if [ -n "${2:-}" ]; then
    link_harness "$target" 0 "basic.$target.opt" optimized || return 1
    binary=$work/basic.$target.opt
  fi
  local expected=$'caught 2\ncleanup then caught 1, cleanups 1\ncaught through a 160 KB frame 1'
  local printed
  printed=$(timeout 60 $(emulator "$target") "$binary") || { echo "exit $?"; return 1; }
  [ "$printed" = "$expected" ] || { echo "printed: $printed"; return 1; }
}

barrier_aborts_before_cleanup() {
  local target=$1
  local binary=barrier.$target${2:+.opt}
  link_harness "$target" 1 "$binary" ${2:-} || return 1
  local printed status
  printed=$(timeout 60 $(emulator "$target") "$work/$binary" 2> "$work/$binary.stderr")
  status=$?
  [ "$status" = 132 ] || { echo "exit $status, not 132"; return 1; }
  [ "$printed" = "before the barrier" ] || { echo "printed: $printed"; return 1; }
}

panic_in_a_tail_aborts() {
  local target=$1
  local binary=tail.$target${2:+.opt}
  link_harness "$target" 3 "$binary" ${2:-} || return 1
  local printed status
  printed=$(timeout 60 $(emulator "$target") "$work/$binary" 2> "$work/$binary.stderr")
  status=$?
  [ "$status" = 132 ] || { echo "exit $status, not 132"; return 1; }
  [ "$printed" = "before the second panic" ] || { echo "printed: $printed"; return 1; }
}

panic_caught_inside_a_cleanup() {
  local target=$1
  local binary=nested.$target${2:+.opt}
  link_harness "$target" 4 "$binary" ${2:-} || return 1
  local printed expected="caught 1, caught inside the cleanup 1, unwinding inside the cleanup 1, unwinding after the catch 0"
  printed=$(timeout 60 $(emulator "$target") "$work/$binary") || { echo "exit $?"; return 1; }
  [ "$printed" = "$expected" ] || { echo "printed: $printed"; return 1; }
}

many_threads() {
  local target=$1
  link_harness "$target" 2 "threads.$target" || return 1
  local printed
  printed=$(timeout 1800 $(emulator "$target") "$work/threads.$target") || { echo "exit $?: $printed"; return 1; }
  [ "$printed" = "threads caught $((16 * rounds))" ] || { echo "printed: $printed"; return 1; }
}

compiles() {
  bash "$rattle_build" --backend llvm "$here/fork/$1" "$work/fork.${1%.*}" && "$work/fork.${1%.*}"
}

refused_with() {
  local source=$1 message=$2
  ! bash "$rattle_build" --backend llvm "$here/fork/$source" "$work/fork.${source%.*}" > "$work/fork.${source%.*}.log" 2>&1 \
    && grep -q -F "$message" "$work/fork.${source%.*}.log"
}

if [ -n "$rattle_build" ]; then
  check "fork: a linear value may be live on a branch that ends in a call returning !" compiles linear_on_diverging_branch.rt
  check "fork: the same value lost by a return is refused" \
    refused_with linear_lost_on_return.rt "a value that can't be dropped is lost here"
  check "fork: extern \"C-unwind\" is refused" refused_with c_unwind_refused.rt 'an `extern fn` whose ABI isn'"'"'t "C"'
  check "fork: the Rust dialect gives a type parameter a Drop bound" compiles dialect_parameter_drops.rs
  check "fork: in Rattle a bare type parameter is linear" \
    refused_with rattle_parameter_is_linear.rt "a value that can't be dropped is lost here"
fi

for target in ${targets//,/ }; do
  check "$target: a function with a personality and no landing pad gets an LSDA covering its calls" lsda_without_pads "$target"
  check "$target: catch ptr null is filter +1, an empty filter is -1" clause_signs "$target"
  check "$target: after -O3 inlines a barrier under a catch, the barrier invoke stays and its filter comes first" \
    inlined_barrier_stays_first "$target"
  check "$target: a call in a function with pads gets a call-site entry with no landing pad" \
    pass_through_site_in_function_with_pads "$target"
  check "$target: freestanding libunwind needs only what unwind.c and runtime.c define" libunwind_needs_only "$target"
  check "$target: lld writes PT_GNU_EH_FRAME and defines __ehdr_start in a static link" static_image_has_its_headers "$target"
  check "$target: the program links with no malloc and nothing undefined" links_without_malloc "$target"
  check "$target: raise, cleanup then resume, and catch, also through a 160 KB probe-stack frame" raise_cleanup_catch "$target"
  check "$target: a barrier aborts with status 132 before any cleanup runs" barrier_aborts_before_cleanup "$target"
  check "$target: a panic that escapes a cleanup's call aborts with status 132" panic_in_a_tail_aborts "$target"
  check "$target: a panic raised and caught inside a cleanup leaves the first one in flight" \
    panic_caught_inside_a_cleanup "$target"
  check "$target: 16 threads each raise and catch $rounds panics" many_threads "$target"
  check "$target, after opt -O3 with inlining: raise, cleanup then resume, and catch" raise_cleanup_catch "$target" optimized
  check "$target, after opt -O3 with inlining: a barrier aborts before any cleanup runs" \
    barrier_aborts_before_cleanup "$target" optimized
  check "$target, after opt -O3 with inlining: a panic that escapes a cleanup's call aborts" panic_in_a_tail_aborts "$target" optimized
  check "$target, after opt -O3 with inlining: a panic caught inside a cleanup" panic_caught_inside_a_cleanup "$target" optimized
done
echo "$failures failed"
[ "$failures" = 0 ]
