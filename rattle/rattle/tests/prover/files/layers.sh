#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A crate with so many contracts that they are checked in pieces hides and passes on what a small one does.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"/{first,second}

# step BUILD STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
}

# refused MESSAGE COMMAND...
refused() {
  if "${@:2}" 2> "$work/errors" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

# Sets $source and $below, from BUILD CRATE DEPENDENCY...
name_inputs() {
  local name
  source=("$work/$1/$2.rt") below=()
  for name in "${@:3}"; do
    source+=(--interface "$work/$1/$name.interface")
    below+=(--contracts "$work/$1/$name.contracts")
  done
}

# state BUILD CRATE SOURCE DEPENDENCY...
state() {
  echo "$3" > "$work/$1/$2.rt"
  name_inputs "$1" "$2" "${@:4}"
  step "$1" interface "$2" "${source[@]}"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}"
}

# prove CRATE PROOFS DEPENDENCY...
prove() {
  echo "$2" > "$work/proofs.antt"
  name_inputs first "$1" "${@:3}"
  proving_step first theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/first/$1.contracts" \
    --antt "Lib.antt=$work/proofs.antt"
}

# large BOUND, which the last function requires.
large() {
  echo 'pub struct Holder { count: u8 }
    impl lib::Model for Holder { ghost Value = { ℕ }; ghost Holder = { λ count. count }; }
    fn secret() -> u8 ensures { 3 ≤ 4 } { 7 }'
  for ((i = 0; i < 260; i++)); do echo "pub fn used$i() -> u8 requires { 1 ≤ 9 } { 7 }"; done
  echo "pub fn last() -> u8 requires { 1 ≤ $1 } { 7 }"
}

library='#[lang = "prelude"] pub mod prelude {}
#[lang = "model"] pub trait Model {}'
middle='pub fn keep(holder: low::Holder) -> low::Holder { holder }'
tactic='from Prim.Native.Nat use ℕ, ◌≤◌
pub small : 3 ≤ 4
small = omega
pub ruleset default_tactic = (small)'

step first logic lib "${logic[@]}"
for build in first second; do
  state $build lib "$library"
done
state first low "$(large 9)" lib
state first mid "$middle" lib low
state first app 'fn main() -> u8 { 7 } pub fn again(it: u8) -> u8 { it }' lib mid
grep -qaE "Rattle-low-contracts-?'[.]piece'" "$work/first/low.contracts"

prove lib ''
prove low "from Rattle.low.crate.contracts use secret-ensures
from Rattle.low.crate.private use Holder-variants
$tactic" lib
prove mid '' lib low
prove app '' lib mid
proving_step first verdict app --fuel 0 "$work"/first/{lib,low,mid,app}.theorem

# Nothing private is in a piece, and an author can't name the pieces.
if grep -qa -e 'secret-ensures' -e 'Holder-variants' "$work/first/low.contracts"; then
  echo 'a piece has something private'
  exit 1
fi
refused secret-ensures prove mid 'from Rattle.low.contracts use secret-ensures' lib low
refused Holder-variants prove mid 'from Rattle.low.contracts use Holder-variants' lib low
refused '⦃the-Holder-read : Holder-read-Hidden {𝓁}⦄' prove mid 'from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.mid.crate.goals as goals
from RattleAssertions.Assertion use Resources
from RattleOwnership.Setting use Setting
same {𝓁} : ⦃R : Resources {𝓁}⦄ ⦃S : Setting {𝓁}⦄ → goals.keep {𝓁} → goals.keep {𝓁}
same it = it' lib low
refused "contracts'" prove mid "use Rattle-low-contracts' as pieces" lib low
refused "contracts'" prove mid "use Rattle.low.contracts' as pieces" lib low
refused "contracts-'" prove mid "use Rattle-low-contracts-' as pieces" lib low

# An item takes its level in either place.
line='from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where'
prove mid "$line
from Rattle.low.contracts use used1-Ghosts
use Rattle.low.contracts {𝓁} as low
same : used1-Ghosts {𝓁} → low.used1-Ghosts
same it = it" lib low

# An edit to a contract changes nothing that a crate passes on without citing it.
state second low "$(large 8)" lib
state second mid "$middle" lib low
if cmp -s "$work"/{first,second}/low.contracts; then
  echo 'the edit changed nothing'
  exit 1
fi
for file in contracts{,.below,.layouts}; do
  cmp "$work"/{first,second}/"mid.$file"
done

# A wrong clause is the only error of a step that states the crate as well.
large 9 | sed 's/used7() -> u8 requires { 1 ≤ 9 }/used7() -> u8 requires { 1 ≤ Type }/' > "$work/second/low.rt"
name_inputs second low lib
refused 'found 1 error' proving_step second theorem low "${source[@]}" "${below[@]}"
