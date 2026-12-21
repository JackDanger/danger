#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Contracts that have one bound cite one definition of what it says of a method, and still say the same.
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
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic" --untracked
}

core=$(dirname "$0")/../../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" \
  $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"

# write CLAUSE [ITEM]: more functions than one task states, and bounds in public, private and higher-ranked forms.
# The impl for `&S` says more of lifetimes in its bound than `count` does, so it can't cite the same.
write() {
  echo 'pub trait Small {
      ghost value: { Self → ℕ };
      fn get(&self) -> u8 ensures small { result < 10 } ensures same { result ≡ value self.now };
      fn pick<T>(&self, it: T) -> T ensures { result ≡ it } { it }
    }
    trait Tiny<A> { fn get(&self, a: A) -> u8 ensures { result < 3 }; }
    pub trait Items<T> { fn items(&self) -> &[T]; }
    pub fn count<T, S: Items<T>>(s: &S) -> usize { s.items().len() }
    impl<T, S: Items<T>> Items<T> for &S { fn items(&self) -> &[T] { S::items(&**self) } }
    pub fn ranked<T>(t: &T) -> u8 where for<'"'a> &'a"' T: Small ensures { result < 10 } { t.get() }'
  for i in {0..149}; do
    echo "pub fn public$i<T: Small>(t: &T) -> u8 ensures { result < 10 } { t.get() }
      fn private$i<T: Tiny<u8>>(t: &T) -> u8 ensures { result < 3 } { t.get($i) }"
  done
  echo "pub fn last<T: Small, U: Small>(t: &T, u: &U) -> u8 $1 { t.pick(u).get() } ${2:-}"
}

below=("$work/app.rt" --interface "$work/core.interface" --contracts "$work/core.contracts")
prove() {
  write "$@" > "$work/app.rt"
  proving_step contracts app "${below[@]}"
  proving_step theorem app "${below[@]}" --contracts "$work/app.contracts" --antt "Lib.antt=$work/Lib.antt"
}

# refused ARGUMENT..: the theorem step has to leave a goal of `last` open
refused() {
  if prove "$@" 2> "$work/errors" || ! grep -q '`last` has goals' "$work/errors"; then
    echo "not refused for its goal: $1"
    exit 1
  fi
}

prove 'ensures { result < 10 }'
grep -aq 'crate-bound-[0-9]*-public' "$work/app.contracts"
# No private function shows in the contracts, whatever its name.
cp "$work/app.contracts" "$work/first.contracts"
prove 'ensures { result < 10 }' 'fn bound() {}'
cmp "$work/app.contracts" "$work/first.contracts"

refused 'ensures { result < 3 }'
# A generic method's default may panic, and nothing relates two bounds on one trait.
refused 'panics_only_if { ⊥ }'
refused 'ensures { result ≡ T-Small.value t.now }'
prove 'ensures { result ≡ U-Small.value u.now }'
