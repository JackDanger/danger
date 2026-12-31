#!/usr/bin/env bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

usage="usage: scripts/arm-hardware.sh build DIR     on x86-64 Linux, with a Rattle toolchain, clang and lld
       scripts/arm-hardware.sh run DIR       on AArch64 Linux, with nothing but DIR

Shows that AArch64 output keeps its orderings on a processor that would break them. qemu cannot: it
runs a guest's threads with x86-64's order, and drops the one between an stlr and a later ldar.

build compiles the programs below for AArch64 with the LLVM back end and with Rattle's own ARM64 one, and
records what the x86-64 build prints. run starts each build ROUNDS times (default 5), and fails if

  - ordering.rs sees a forbidden outcome, or never sees the one that its control allows,
  - another program prints anything else than on x86-64.

build also edits a program step by step while the daemon of the \`rattle\` back end is up, which changes
its last executable in place where it can. run starts what each step left."

tests=rattle/rattle/tools/mir-llvm/tests
programs=(
  "$tests"/programs/{atomic_parity,dyn_iterators,many_threads,mpmc,mpsc_rearm,seq_cst_local_fence,store_buffering,threads}.rs
  "$tests"/litmus/peterson_counter.dg
  bench/agent/handoff/handoff.dg
  bench/native/{inbox,ordinary_lock,stream}.dg
)

# Each step is one edit of the program before: other numbers, code that grows twice, a new function with
# a new string, a new method table, and the way back.
edits() {
  local danger=$1 out=$2 dir=$2/edited step target
  mkdir -p "$dir"
  export DANGER_TARGET_DIR=$PWD/$dir/target
  for step in 0 1 2 3 4 5 6; do
    {
      echo 'use std::fmt::Display;'
      echo 'fn work(n: u64) -> u64 {'
      echo "    let mut total = $((step == 6 ? 0 : step)) + n;"
      if [ "$step" -ge 2 ] && [ "$step" -le 5 ]; then
        echo '    for i in 0..n { total = total.wrapping_mul(31).wrapping_add(i ^ (total >> 7)); }'
      fi
      if [ "$step" -ge 3 ] && [ "$step" -le 5 ]; then
        echo '    let mut all: Vec<u64> = (0..n).map(|i| i.wrapping_mul(total) % 1009).collect();'
        echo '    all.sort();'
        echo '    for (at, it) in all.iter().enumerate() { total = total.rotate_left(5) ^ (it + at as u64); }'
      fi
      if [ "$step" -ge 4 ] && [ "$step" -le 5 ]; then echo '    total += told("a string that is new", n);'; fi
      if [ "$step" -eq 5 ]; then
        echo '    let shown: [Box<dyn Display>; 2] = [Box::new(n), Box::new("five")];'
        echo '    for it in &shown { println!("{it}"); }'
      fi
      echo '    total'
      echo '}'
      if [ "$step" -ge 4 ] && [ "$step" -le 5 ]; then
        echo 'fn told(words: &str, n: u64) -> u64 { println!("{words} {n}"); words.len() as u64 }'
      fi
      echo 'fn main() { for n in [3, 40, 500] { println!("{}", work(n)); } }'
    } > "$dir/program.rs"
    for target in aarch64 x86_64; do
      env -u DANGER_NO_DAEMON "$danger" build "$dir/program.rs" --backend rattle --unproved --target "$target" -o "$dir/$target" > /dev/null
      cp "$dir/$target" "$dir/$step.$target"
    done
    timeout 60 "$dir/$step.x86_64" > "$dir/$step.printed"
    [ -x "$dir/$step.aarch64" ]
  done
  env -u DANGER_NO_DAEMON "$danger" daemon stop > /dev/null 2>&1 || true
  unset DANGER_TARGET_DIR
  find "$dir/target" -delete
}

build() {
  local root danger out=$1 program name backend
  root=$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
  danger=${DANGER:-$root/target/release/danger}
  mkdir -p "$out"
  export DANGER_NO_DAEMON=1
  for program in "$tests/litmus/ordering.rs" "${programs[@]}"; do
    name=$(basename "${program%.*}")
    for backend in llvm rattle; do
      "$danger" build "$root/$program" --unproved --release --backend "$backend" --target aarch64 --output "$out/$name.$backend" > /dev/null
    done
    [ "$name" = ordering ] && continue
    "$danger" build "$root/$program" --unproved --release --backend llvm --target x86-64 --output "$out/$name.x86-64" > /dev/null
    timeout 120 "$out/$name.x86-64" | LC_ALL=C sort > "$out/$name.expected"
  done
  edits "$danger" "$out"
}

run() {
  local dir=$1 failed=0 round expected name backend
  [ "$(uname -m)" = aarch64 ] || { echo "this machine is no AArch64" >&2; exit 2; }
  for expected in "$dir"/edited/*.printed; do
    name=${expected%.printed}
    if timeout 60 "$name.aarch64" 2> "$dir/err" | cmp - "$expected"; then
      echo "edit $(basename "$name") agrees with x86-64"
    else
      echo "FAILED: edit $(basename "$name") differs from x86-64"
      tail -n 5 "$dir/err"
      failed=1
    fi
  done
  for backend in llvm rattle; do
    for ((round = 1; round <= ${ROUNDS:-5}; round++)); do
      echo "== ordering.$backend, round $round"
      timeout 600 "$dir/ordering.$backend" weak || failed=1
    done
    for expected in "$dir"/*.expected; do
      name=$(basename "$expected" .expected)
      for ((round = 1; round <= ${ROUNDS:-5}; round++)); do
        if timeout 300 "$dir/$name.$backend" 2> "$dir/err" | LC_ALL=C sort | cmp -s - "$expected"; then
          continue
        fi
        echo "FAILED: $name.$backend, round $round, differs from x86-64"
        tail -n 5 "$dir/err"
        failed=1
        break
      done
      [ "$round" -le "${ROUNDS:-5}" ] || echo "$name.$backend agrees with x86-64"
    done
  done
  return "$failed"
}

case ${1:-}:${2:-} in
  build:?*) build "$2" ;;
  run:?*) run "$2" ;;
  -h:|--help:) echo "$usage" ;;
  *) echo "$usage" >&2; exit 2 ;;
esac
