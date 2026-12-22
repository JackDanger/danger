#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Three errors about hidden types reword antt's, so they depend on its words.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "$work/$2.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

cat > "$work/specs.antt" << END
from RattleOwnership.Formula use Definition, ftrue
from std.Option use none
pub from RattleOwnership.Model use number_of
abbrev pub owns_nothing {𝓁} : Definition {𝓁}
owns_nothing = record { owned = λ _ _. ftrue; lent = λ _ _ _. ftrue; pinned = none }
END

# prove_lib MEMBERS, of a token that a hidden type holds.
prove_lib() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[lang = "model"] pub trait Model {}
#[lang = "owns"] pub unsafe trait Owns {}
pub struct Token;
unsafe impl<level l> Owns for Token logic l { ghost Value = { ℕ }; $1 ghost definition = { specs.owns_nothing }; }
pub struct Holder { token: Token }
impl Model for Holder { ghost Value = { ℕ }; ghost Holder = { λ token. token }; }
END
  proving_step contracts lib --antt "Lib.antt=$work/specs.antt" &&
    proving_step theorem lib --contracts "$work/lib.contracts"
}

# prove_app BINDERS, of a definition that cites a goal.
prove_app() {
  cat > "$work/proofs.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.app.crate.goals as goals
from Rattle.lib.contracts use Holder-read-Hidden
from RattleAssertions.Assertion use Resources
from RattleOwnership.Setting use Setting
same {𝓁} : $1 ⦃R : Resources {𝓁}⦄ ⦃S : Setting {𝓁}⦄ → goals.keep {𝓁} → goals.keep {𝓁}
same it = it
END
  proving_step theorem app "${below[@]}" --contracts "$work/app.contracts" --antt "Lib.antt=$work/proofs.antt"
}

step logic lib "${logic[@]}"
settled='ghost decode = { λ ends model. specs.number_of (ends (specs.number_of model)) };'
refused 'add `ghost reads_ends' prove_lib "$settled"
prove_lib "$settled ghost reads_ends = { true };"

prove_lib 'ghost decode = { λ _. specs.number_of };'
step interface lib "$work/lib.rt"
below=(--interface "$work/lib.interface" --contracts "$work/lib.contracts")
echo 'pub fn keep(holder: lib::Holder) -> lib::Holder { holder }' > "$work/app.rt"
proving_step contracts app "${below[@]}"

binder='⦃the-Holder-read : Holder-read-Hidden {𝓁}⦄'
refused "$binder" prove_app ''
prove_app "$binder"

# prove_loop BINDERS, of an invariant that mentions no hidden type.
prove_loop() {
  cat > "$work/invariants.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where
from Rattle.app.crate.given use spin-given
from Rattle.lib.contracts use Holder-read-Hidden
abbrev pub spin {𝓁} : $1 spin-given {𝓁, _}
spin = record { forever = λ _. Unit {0} }
END
  proving_step theorem app "${below[@]}" --contracts "$work/app.contracts" --antt "Invariants.antt=$work/invariants.antt"
}

echo "pub fn spin() { 'forever: loop {} }" > "$work/app.rt"
proving_step contracts app "${below[@]}"
refused '`spin` takes `Holder-read-Hidden`' prove_loop "$binder →"

# Two variants can't share a model's function.
cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[lang = "model"] pub trait Model {}
pub enum Twins { given, make_given }
impl Model for Twins { ghost Value = { ℕ }; ghost make_given = { 1 }; }
END
proving_step contracts lib
refused "can't yet check" proving_step theorem lib --contracts "$work/lib.contracts"
