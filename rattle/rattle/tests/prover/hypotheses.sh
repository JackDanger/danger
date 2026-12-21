#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The tactic isn't given the law of a type that neither its goal nor proofs/ mentions.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

step() {
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/$1" "${logic[@]}" "${@:2}"
}

cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}
#[lang = "owns"] pub unsafe trait Owns {}

pub struct Token<T>(T);

unsafe impl<T> Owns for Token<T> {
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost agrees = { true };
    ghost definition = {
        record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None }
    };
}

pub fn smaller(x: u8) requires { x < 3 } ensures { x < 4 } {}
END

printf 'mod specs {𝓁} where\npub from RattleOwnership.Formula use ftrue\n' > "$work/Specs.antt"
cat > "$work/Proofs.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
use Rattle.lib.crate.goals {𝓁} as goals
pub from native.List use lengths as default_tactic

pub Token-agrees-by_hand : goals.Token-agrees
Token-agrees-by_hand = grind
END

step logic
source=(--checked-logic "$work/logic" "$work/lib.rt")
step contracts "${source[@]}" --antt "Lib.antt=$work/Specs.antt"
step theorem "${source[@]}" --contracts "$work/contracts" --antt "Lib.antt=$work/Proofs.antt"

answers=$work/theorem.cache/Rattle-lib-crate-answers.oantt
grep -q Token-agrees-Hidden "$work/contracts"
grep -q smaller-returns "$answers"
if grep -q Token-agrees-Hidden "$answers"; then
  echo "the tactic was given Token's law"
  exit 1
fi

# A lemma of its set may ask for the law.
"$RATTLE" interface --crate-name lib --library-crates lib --threads 8 --output "$work/interface" "$work/lib.rt"
echo 'fn three() -> u8 ensures { result ≡ specs.n } { 3 } fn main() {}' > "$work/app.rt"
printf 'from Prim.Native.Nat use ℕ\nunfoldable pub n : ℕ\nn = 3\n' > "$work/AppSpecs.antt"
cat > "$work/AppProofs.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
from Rattle.lib.contracts {𝓁} use Token-agrees-Hidden
from Rattle.app.specs use n
from native.List use lengths
from std.Path use refl, ◌≡◌

pub by_its_law : ⦃law : Token-agrees-Hidden⦄ → n ≡ 3
unfolding n
by_its_law = refl

pub ruleset default_tactic = (lengths, by_its_law)
END
"$RATTLE" theorem --crate-name app --library-crates lib --threads 8 --output "$work/app.theorem" "${logic[@]}" \
  --checked-logic "$work/logic" --untracked "$work/app.rt" --interface "$work/interface" \
  --contracts "$work/contracts" --antt "Lib.antt=$work/AppProofs.antt" --spec "Lib.antt=$work/AppSpecs.antt"

# The lemma may be among the invariants, so that no other file names the law.
sed 's/^mod proofs/mod invariants/; /default_tactic/d; /native.List/d' "$work/AppProofs.antt" > "$work/AppInvariants.antt"
cat > "$work/AppProofs.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
from Rattle.app.crate.invariants {𝓁} use by_its_law
from native.List use lengths

pub ruleset default_tactic = (lengths, by_its_law)
END
"$RATTLE" theorem --crate-name app --library-crates lib --threads 8 --output "$work/app.theorem" "${logic[@]}" \
  --checked-logic "$work/logic" --untracked "$work/app.rt" --interface "$work/interface" \
  --contracts "$work/contracts" --antt "Lib.antt=$work/AppProofs.antt" --spec "Lib.antt=$work/AppSpecs.antt" \
  --antt "Invariants.antt=$work/AppInvariants.antt"
