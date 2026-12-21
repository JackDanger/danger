#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# No number in the logic stops a proof. These programs are wide or deep.
source "$(dirname "$0")/steps.sh"
size=260

# step STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$1" --crate-name "$2" --library-crates lib --threads 8 --output "$work/$2.$1" \
    --max-type-depth $((size + 2)) "${@:3}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
}

repeated() {
  for ((i = 0; i < $2; i++)); do printf '%s' "$1"; done
}

# nested NAME COUNT POINTER declares `NAME0` and so on, each of which holds the one before.
nested() {
  echo "struct ${1}0(u8);"
  for ((i = 1; i <= $2; i++)); do echo "struct $1$i($3$1$((i - 1)));"; done
}

{
  echo '#[lang = "prelude"] pub mod prelude { pub use crate::{Copy, Sync}; }
    #[lang = "copy"] pub trait Copy {}
    #[lang = "sync"] pub unsafe trait Sync {}
    pub fn share<T: Sync>(_value: &T) {}'
  nested Inner $size ""
  for ((i = 0; i <= size; i++)); do echo "impl Copy for Inner$i {}"; done
  echo "pub struct Hidden(Inner$size); impl Copy for Hidden {}"
} > "$work/lib.rt"

step logic lib "${logic[@]}"
step interface lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"

# Takes a crate's source, and then the theorem step's options.
prove() {
  local source=(--interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt")
  echo "$1" > "$work/app.rt"
  proving_step contracts app "${source[@]}"
  proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${@:2}"
}

# Takes a crate's source, and words that its theorem's errors have.
told() {
  if ! fails prove "$1" || ! grep -qF "$2" "$work/errors"; then
    echo "expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
}

prove 'pub fn copy(it: &lib::Hidden) -> lib::Hidden { *it }'
if grep -qF Passed "$work/app.contracts"; then
  echo "a crate passed on the standard library's contracts"
  exit 1
fi

# Each step is a field, a load and the place behind it.
prove "$(nested Own 90 "&'static mut ") fn set(it: &mut Own90) { it$(repeated .0 91) = 1; }"
prove "$(nested Far 32 "$(repeated "&'static " 16)") fn share(it: &Far32) { lib::share(it) }"
prove "struct Wide($(repeated "u8, " $size)); fn share(it: &Wide) { lib::share(it) }"

# The answer has a case for each triple.
answer='record { returns = λ _. refl }'
{
  echo 'from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
from Prim.Native.Nat use suc, zero
from Rattle.app.crate.needs use same-needs
from std.Path use refl
pub same {𝓁} : (ghosts : _) → same-needs {𝓁} ghosts'
  for i in {0..7}; do
    echo "same (record { triple = $(repeated "suc (" $i)zero$(repeated ")" $i) }) = $answer"
  done
  echo "same _ = $answer"
} > "$work/Lib.antt"
triple='partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ x result. result ≡ x)'
prove "fn same(x: u8) -> u8 spec { λ run. $triple $(repeated "× $triple " 8) } { x }" \
  --antt "Lib.antt=$work/Lib.antt"

# Each default takes all the members before it, and a bound has each of its trait's methods.
prove "pub trait Many { $(printf 'ghost g%s: { Self → Type 0 } = { λ _. ⊤ }; ' {1..24}) } impl Many for u8 {}"
prove "pub trait Many { $(printf 'fn m%s(&self); ' {1..200}) }"

# A type inside another instance of itself isn't recursive.
prove 'struct Wrap<T>(T); struct Pair(Wrap<[u8; 2]>); fn share(it: &Wrap<Wrap<Pair>>) { lib::share(it) }'
# This one is, and its crate proves once that it is `Sync`.
prove "struct Wrap<T>(T); struct Ring(Wrap<&'static Ring>); fn share(it: &Wrap<Ring>) { lib::share(it) }"

# This one has 2^48 parts.
two='struct Two<T>(T, T); impl<T: Copy> Copy for Two<T> {}'
huge="$(repeated "Two<" 48)u8$(repeated ">" 48)"
prove "$two fn share(it: &$huge) { lib::share(it) }"
prove "$two fn copy(it: &$huge) -> $huge { *it }"

# It holds 2^40 loans.
prove "struct Two<T>(T, T); fn pass<'a>(it: $(repeated "Two<" 40)&'a mut u8$(repeated ">" 40)) -> $(repeated "Two<" 40)&'a mut u8$(repeated ">" 40) { it }"

# Each impl has two bounds, so the witness has 2^13 parts.
prove "trait A { fn a(&self) -> u8; } trait B { fn b(&self) -> u8; } struct W<T>(T);
  impl A for u8 { fn a(&self) -> u8 { 1 } } impl B for u8 { fn b(&self) -> u8 { 2 } }
  impl<T: A + B> A for W<T> { fn a(&self) -> u8 { self.0.b() } }
  impl<T: A + B> B for W<T> { fn b(&self) -> u8 { self.0.a() } }
  fn call(it: &$(repeated "W<" 13)u8$(repeated ">" 13)) -> u8 { it.a() }"

# Each of these strings is a static of its own.
prove "struct Row(&'static [u8; 7], &'static [u8; 5]); fn get() -> &'static [u8; 5] { ROWS[7].1 }
  static ROWS: [Row; 2125] = [$(seq -w 2125 | sed 's/.*/Row(b"key&", b"v&"),/')];"

# Its clauses are parsed on several threads, whose stacks mustn't crowd out antt's check.
(
  ulimit -v $((12 << 20))
  printf 'pub fn f%s(x: u8) -> u8 ensures { result ≡ x } { x }\n' {1..400} > "$work/app.rt"
  proving_step contracts app --interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt"
)
