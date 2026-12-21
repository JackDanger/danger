#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A type's `facts` are a goal of its own crate, and no two types' laws rest on each other.
source "$(dirname "$0")/steps.sh"

step() {
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/lib.$1" "${@:2}"
}

proving_step() {
  step "$@" "$work/lib.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# prove FACT ANSWERS, for two types that hold each other and that nothing uses.
prove() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[lang = "model"] pub trait Model {}
pub struct One { pub other: *const Other }
pub struct Other { pub one: *const One }
impl Model for One { ghost Value = { ℕ }; ghost One = { λ _. 0 }; ghost facts = { λ n. $1 }; }
impl Model for Other { ghost Value = { ℕ }; ghost Other = { λ _. 0 }; ghost facts = { λ n. $1 }; }
END
  cat > "$work/proofs.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.lib.contracts as contracts
use Rattle.lib.crate.goals as goals
from RattleAssertions.Assertion use Resources
from RattleOwnership.Setting use Setting
from RattleTyping.Rules.StatedFacts use assumed_by, by_decoding
from std.Path use refl
mod _ {𝓁} ⦃R : Resources {𝓁}⦄ ⦃S : Setting {𝓁}⦄ where
$2
END
  proving_step contracts &&
    proving_step theorem --contracts "$work/lib.contracts" --antt "Lib.antt=$work/proofs.antt"
}

# answer TYPE USE, which looks that use up among what the law may assume.
answer() {
  cat << END
  pub $1-facts-by_hand : goals.$1-facts {𝓁}
  $1-facts-by_hand runtime markers callees hold builtins _ _ _ _ _ =
      let assumed = assumed_by runtime markers callees goals.$1-facts-uses hold contracts.$2 refl in
      by_decoding ⦃B = builtins⦄ λ _ _. omega
END
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

step logic "${logic[@]}"
apart=$(answer One Other-ownership; answer Other One-ownership)
prove 'n < 1' "$apart"
refused 'add `Other-facts-by_hand' prove 'n < 1' "$(answer One Other-ownership)"
refused 'omega' prove '0 < n' "$apart"
refused 'none' prove 'n < 1' "$(answer One Other-facts-use; answer Other One-facts-use)"
refused 'none' prove 'n < 1' "$(answer One One-facts-use; answer Other One-ownership)"

# A model gives no values to a type that recurs through a reference. That error rewords another.
cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[lang = "model"] pub trait Model {}
pub struct Link<T: 'static>(&'static T);
pub struct Chain(Link<Chain>);
impl Model for Chain { ghost Value = { ⊤ }; ghost Chain = { λ _. tt }; ghost any = { tt }; }
END
prove_as_written() {
  proving_step contracts && proving_step theorem --contracts "$work/lib.contracts"
}
refused 'recur through `Link`' prove_as_written
