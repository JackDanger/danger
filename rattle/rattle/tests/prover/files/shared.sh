#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Two functions' closures may read one large constant, which is then among the items of both.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

# step STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$1" --crate-name "$2" --library-crates core --threads 8 --output "$work/$2.$1" "${@:3}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

core=$(dirname "$0")/../../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" \
  $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"

# prove CLAUSE
prove() {
  echo "const T: [u32; 200] = { let mut t = [0; 200]; let mut i = 0; while i < 200 { t[i] = 7; i += 1; } t };
    fn a() -> u32 { let f = |i: usize| T[i % 200]; f(0) }
    fn b() -> u32 $1 { let f = |i: usize| T[i % 200]; f(1) }" > "$work/app.rt"
  proving_step theorem app "$work/app.rt" --interface "$work/core.interface" --contracts "$work/core.contracts" \
    --antt "Lib.antt=$work/Lib.antt"
}

prove ''
if prove 'ensures { result ≡ 8 }' 2> /dev/null; then
  echo "a false clause was proved"
  exit 1
fi

# A large public constant with a value is stated privately, where its own closure has to find it: in a
# program's one step, and in a library's two.
echo 'pub const P: [u32; 200] = { let _f = |i: u32| i; [7; 200] };
  pub fn c() -> u32 { let f = |i: usize| P[i % 200]; f(0) }' > "$work/own.rt"
below=("$work/own.rt" --interface "$work/core.interface" --contracts "$work/core.contracts")
proving_step theorem own "${below[@]}" --antt "Lib.antt=$work/Lib.antt"
proving_step contracts own "${below[@]}"
proving_step theorem own "${below[@]}" --contracts "$work/own.contracts" --antt "Lib.antt=$work/Lib.antt"
