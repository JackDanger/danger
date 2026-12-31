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
  - another program prints anything else than on x86-64."

tests=rattle/rattle/tools/mir-llvm/tests
programs=(
  "$tests"/programs/{atomic_parity,dyn_iterators,many_threads,mpmc,mpsc_rearm,seq_cst_local_fence,store_buffering,threads}.rs
  "$tests"/litmus/peterson_counter.dg
  bench/agent/handoff/handoff.dg
  bench/native/{inbox,ordinary_lock,stream}.dg
)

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
}

run() {
  local dir=$1 failed=0 round expected name backend
  [ "$(uname -m)" = aarch64 ] || { echo "this machine is no AArch64" >&2; exit 2; }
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
