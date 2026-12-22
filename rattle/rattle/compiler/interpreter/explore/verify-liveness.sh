#!/usr/bin/env bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

# Exercise the interpreter's actual graph code without constructing a
# Machine for each synthetic state. Use a Rattle built from this checkout.
set -euo pipefail
compiler=$(realpath "${1:?usage: verify-liveness.sh COMPILER}")
cd "$(dirname "$0")/../../.."
source bootstrap/steps.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp compiler/interpreter/src/liveness.rt "$work/liveness.rt"
cp compiler/interpreter/explore/liveness_graph.rt "$work/main.rt"
inputs=()
for crate in $(crates library/std); do
    spec="$(name "$crate")=$(root "$crate")"
    for dep in $(dependencies "$crate"); do
        spec+=",$(name "$dep")"
    done
    inputs+=("$spec")
done
"$compiler" build --unproved --library-crates core,os,access,heap,global,alloc,std \
    --crate-name liveness_graph --output "$work/check" "${inputs[@]}" "liveness_graph=$work/main.rt,core,std"
"$work/check"
