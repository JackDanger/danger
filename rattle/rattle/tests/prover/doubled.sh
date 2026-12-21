#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A function or a constant may have a type's or a trait's name. These check the clauses and the limit of
# whichever comes second.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# prove SOURCE ARGUMENT...
prove() {
  echo "$1" > "$work/app.rt"
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/tactic.antt" "${@:2}"
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/app.rt" "$work/errors"
    exit 1
  fi
}

step logic lib "${logic[@]}"
cat > "$work/tactic.antt" << 'END'
from Prim.Native.Nat use ℕ, ◌≤◌
pub at_least_zero : (n : ℕ) → 0 ≤ n
at_least_zero _ = omega
pub ruleset default_tactic = (at_least_zero)
END

# It isn't taken for a closure, whose clauses aren't checked for a tuple of one, or for a body's item.
single='fn closure(t: &(((u8, u8), u8),)) -> u8 ensures { result ≡ t.now.0.1 }'
refused 'tuple of one' prove "type closure = u8; unsafe extern \"C\" { pub safe $single; }"
refused 'tuple of one' prove "type closure = u8; pub $single { t.0.0.1 }"
prove 'type block = u8; unsafe extern "C" { pub safe fn block(); }'

# T-Score is the bound that the header writes.
score() {
  echo "pub trait Score$1 { ghost value: { ℕ }; fn $2() -> u8 ensures { result ≡ value }; }"
}
traits="pub mod base { $(score '' low) } pub fn Score() {} $(score ': base::Score' high)"
best='pub fn best<T: Score>() -> u8 ensures { result ≡ T-Score.value }'
prove "$traits $best { T::high() }"
refused 'has goals' prove "$traits $best { T::low() }"

# The same goes for another crate's trait.
echo "$traits" > "$work/lib.rt"
step interface lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"
lib=(--interface "$work/lib.interface" --contracts "$work/lib.contracts")
prove "use lib::Score; $best { Score(); T::high() }" "${lib[@]}"
refused 'has goals' prove "use lib::Score; $best { T::low() }" "${lib[@]}"

# A variant can't pass for the number.
refused 'both a variant and' prove 'pub enum Mode { A, B } pub const A: u8 = 1; pub const B: u8 = 1;
pub fn f() ensures { types.A ≡ types.B → ⊥ } {}'
refused 'has no `A-Constant`' prove 'pub enum Mode { A } const A: u8 = 1; mod A { pub const Constant: u8 = 2; }
pub fn f() -> u8 ensures { result ≡ types.A-Constant } { 2 }'

# Nor for a constant of its own type, or one whose name has a count.
refused 'has this name in' prove 'pub enum Mode { Off, SAFE } pub const SAFE: Mode = Mode::Off;
pub fn pick() -> Mode ensures { result ≡ types.SAFE } { Mode::SAFE }'
refused 'has this name in' prove 'pub enum Mode { Off, SAFE } const SAFE: &Mode = &Mode::Off;
pub fn pick() -> Mode ensures { result ≡ types.SAFE } { Mode::SAFE }'
refused 'has this name in' prove 'pub enum Mode { Off, SAFE } type SAFE = u8; pub const SAFE: Mode = Mode::Off;
pub fn pick() -> Mode ensures { result ≡ types.SAFE } { Mode::SAFE }'
refused 'has this name in' prove 'pub enum Mode { A, B } trait A {} const A: u8 = 1; pub fn f() ensures { types.A ≡ types.B → ⊥ } {}'

# Nor can a struct, if a clause could name the constant.
refused 'has this name in' prove 'struct SAFE {} const SAFE: bool = false; pub fn f() ensures { types.SAFE } {}'
prove 'pub struct ONLY {} pub const ONLY: ONLY = ONLY {};'

# A line of the table limits both.
echo 'pub mod Allows' > "$work/specs.antt"
cat > "$work/table.antt" << 'END'
from Prim.Native.String use String
from RattleDescriptions.Mode use Allowance, no_more
from std.List use List, [], ◌∷◌
abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})
allowances = [
  ("run", no_more),
]
END

limited() {
  prove "fn loud() {} $1" --spec "Lib.antt=$work/specs.antt" --spec "Allows.antt=$work/table.antt"
}

limited 'pub trait run { fn one() {} } pub fn run() {}'
refused 'goal loud-effects' limited 'pub trait run { fn one() {} } pub fn run() { loud() }'
refused 'goal loud-effects' limited 'pub struct run { pub a: u8 } pub fn run() { loud() }'
refused 'goal loud-effects' limited 'pub fn run() {} pub trait run { fn one() { loud() } }'
