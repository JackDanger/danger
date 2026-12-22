#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the limit on a chain of generic awaits doesn't depend on the order of its functions.
# It takes core as Bazel built it, and runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../../library/core/core.rti")
mkdir -p "$1"
cd "$1"

# build LENGTH ORDER
build() {
    {
        echo 'fn main() -> u8 { 0 } async fn f0<T: Drop>(value: T) {}'
        for n in $(seq "$1"); do echo "async fn f$n<T: Drop>(value: T) { f$((n - 1))(value).await }"; done
    } | "$2" > app.rt
    "$rattle" build --unproved --crate-name app --output app "core=$core" app=app.rt,core
}

for order in cat tac; do
    build 128 $order
    build 129 $order 2> errors && exit 1
    grep -q 'nests too deeply' errors
done
