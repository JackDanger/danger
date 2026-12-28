#!/usr/bin/env bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
shopt -s inherit_errexit

usage="usage: tools/stack-depth/arm64.sh COMPILER

Checks on x86-64 Linux that the stack of the AArch64 compiler is bounded, as README.md says. COMPILER is an
x86-64 compiler of this checkout, such as build/fast/rattle. First run
dev/aarch64-native.sh --link-for aarch64-linux COMPILER, which writes the MIR that this reads."

case ${1:-} in -h | --help) echo "$usage"; exit 0 ;; esac
[ $# -eq 1 ] || { echo "$usage" >&2; exit 2; }
given=$(realpath "$1")
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh

out=build/stack-depth
mkdir -p "$out/shapes"
inputs=()
for crate in $(crates tools/stack-depth); do
  names=
  for dependency in $(dependencies "$crate"); do names+=,$(name "$dependency"); done
  crate_name=$(name "$crate")
  inputs+=("${crate_name//-/_}=$(root "$crate")$names")
done
"$given" build --unproved --library-crates core,os,access,heap,global,alloc,std --crate-name stack_depth \
  --output "$out/stack_depth" "${inputs[@]}"

shapes=tools/stack-depth/tests/shapes
for crate in $(crates "$shapes"); do
  for kind in interface codegen-interface mir; do source_step "$given" "$out/shapes" "$crate" "$kind"; done
done
"$out/stack_depth" shapes $((1 << 20)) "$shapes/arm64.txt" "$out"/shapes/*.mir --arm64

megabytes=$(sed -n 's/^pub const WORKER_STACK_BYTES: usize = \([0-9]*\) << 20;$/\1/p' compiler/limits/src/lib.rt)
"$out/stack_depth" rattle $((megabytes << 20)) compiler/cli/tests/recursion/arm64.txt build/aarch64-aarch64-linux/*.mir --arm64
