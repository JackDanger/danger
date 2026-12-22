-- expect: accept
-- nf: choice₀
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The prelude states mere propositions, sets, ⊥/¬/Dec and propositional truncation, and the
-- built-in module `Prim.Axiom` (imported below) states the classical principles Lem and Ac as
-- TYPES (docs/elaborator/s1-pipeline.md §1.4): a development that wants
-- excluded middle takes it as a parameter and never gets it as a theorem. Here an anonymous module
-- over (lem : LEM) decides a proposition with it, the truncation's recursion collapses a truncated
-- proof into a proposition, and AC is a type one can abstract over; its normal form at levels 0, 0
-- pins the exact formulation (HoTT Book (3.8.3)).
from Prim.Axiom use Lem, Ac

abbrev IsProp-⊥ : IsProp ⊥
IsProp-⊥ = elim [ ]

-- truncation recursion into a proposition: a merely-given contradiction is a contradiction
abbrev untrunc-⊥ : ∥ ⊥ ∥₁ → ⊥
untrunc-⊥ = ∥∥₁_rec IsProp-⊥ (λ e. e)

mod _ (lem : Lem {0}) where
  abbrev decided : Dec ⊥
  decided = lem ⊥ IsProp-⊥

postulated-choice : Ac {0, 0} → Ac {0, 0}
postulated-choice ac = ac

abbrev choice₀ : Type 1
choice₀ = Ac {0, 0}
