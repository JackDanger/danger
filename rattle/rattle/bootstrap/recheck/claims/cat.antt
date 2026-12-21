-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What `tests/programs/cat` claims.

from Rattle.cat.specs use Copying, Exits
from Rattle.std.specs.Lemmas.Claims use AlwaysOfCalls, EndsOfCalls
from RattleGenerated.Logic.Special use Both
from RattleGuarantees.Guarantee use Claim
from RattleLinuxInputs.Inputs use Inputs
from std.Bool use false, true
from std.Option use none

abbrev pub claim : Inputs → Claim {0, 0}
claim _ = record {
  always = AlwaysOfCalls Copying;
  ensures = EndsOfCalls Copying λ status calls. Both {0, _, _} (Unit {0}) (Exits status calls);
  may_panic = false;
  total = none;
  detaches = true;
  limit = none;
}
