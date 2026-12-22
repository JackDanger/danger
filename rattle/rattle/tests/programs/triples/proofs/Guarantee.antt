-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What the verdict claims. This fails if `main` loses a mark or a clause.
from RattleGenerated.Prelude use ThisTarget
mod Guarantee ⦃this_target : ThisTarget⦄ where

from Rattle.triples.contracts use main-guarantee
from RattleGuarantees.Guarantee use NoIo, usual_assumptions
from std.Bool use false
from std.Option use none, some
from std.Path use refl, ◌≡◌

its_claim {𝓁} : main-guarantee {𝓁} ≡ λ _. record {
  always = NoIo;
  ensures = λ status _. status ≡ 7;
  may_panic = false;
  total = some usual_assumptions;
  detaches = false;
  limit = none;
}
its_claim = refl
