-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The executable that the backend makes of these crates meets any claim that is proved of them.

from Build.Crates use value as crates
from Build.Indices use value as indices
from Build.Statics use value as statics
from Build.Whole use limits, main
from RattleGuarantees.Guarantee use Claim
from RattleGuarantees.Verified use IsVerified
from RattleLanguage.Target use x86_64
from RattleLinux.SystemCalls use linux_calls
from RattleLinuxInputs.Inputs use Inputs, linux_loader
from RattleMini.Index use find
from RattleMini.Linker.Directory use Hints
from RattleMiniProof.Index use AreIndices, Meets, meets_claim
from std.Path use fun_ext, refl, subst, ◌≡◌

are_indices : AreIndices limits crates indices main statics
unfolding find
are_indices =
    record { types = refl; impls = refl; functions = refl; thread_locals = refl; statics = refl }

abbrev pub Wanted : (Inputs → Claim {0, 0}) → Type 0
Wanted claim =
    IsVerified x86_64 limits linux_calls linux_loader crates main claim
    × ((hints : Hints) → Meets limits crates indices main statics hints claim)

pub result : (proved claim : Inputs → Claim {0, 0})
    → proved ≡ claim
    → IsVerified x86_64 limits linux_calls linux_loader crates main proved
    → Wanted claim
result _ claim same verified =
    let moved = subst (IsVerified x86_64 limits linux_calls linux_loader crates main) same verified in
    (moved, λ hints. meets_claim limits crates indices main statics are_indices hints claim moved)

pub for_each_input : (a b : Inputs → Claim {0, 0}) → ((inputs : Inputs) → a inputs ≡ b inputs) → a ≡ b
for_each_input _ _ = fun_ext
