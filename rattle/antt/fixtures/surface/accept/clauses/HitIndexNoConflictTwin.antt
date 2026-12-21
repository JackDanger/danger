-- expect: accept
-- nf: viaSeg
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (The helper `at` is written by clauses, where the index `i` is its own argument: matches
-- §12.2.)
-- A family indexed by a higher inductive type gets nothing from its index equations: by
-- docs/surface-syntax.md §2.3 rule 3 and matches §7 the cases of `onlyL : At
-- left → ℕ` each get an equation in `Id Interval` — `left = left` for atL, `left = right` for
-- atR — and at a HIT neither simplifies: point constructors there are neither injective nor
-- disjoint (seg identifies left and right, and discharging `left = left` would need K), so there
-- is no derived NoConfusion for Interval — by the theory (HIT index types, never), not
-- for want of one. So no case is impossible (an equation at a HIT index type is
-- reported stuck), and neither pattern is a value of `At left` as far as antt can see: a match at
-- `At left` itself cannot be checked against what it compiles to (matches §13).
-- This is the honest twin of reject/clauses/HitIndexNoConflict.antt: both cases written, the match
-- made at a VARIABLE index in a helper that takes the equation, as
-- accept/clauses/StuckIndexEquation.antt does at ℕ. Why the reject's case of atR can never be dismissed: `At
-- left` has a closed inhabitant besides atL — atR carried along seg — and the pinned normal form
-- is `onlyL` AT it: coe in the family computes atR to formal coercions (two nested fcoe) at
-- At left (docs/kernel/kan-data.md "Coercion"), the eliminator goes through each by coercing
-- the atR method's result in the motive (docs/kernel/eliminators.md), and coe at ℕ is the
-- identity: suc zero, the atR case's answer.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Interval : Type 0 where
  left right : Interval
  seg : (i : 𝕀) → Interval [ i = 0 ↦ left | i = 1 ↦ right ]

data At : Interval → Type 0 where
  atL : At left
  atR : At right

abbrev at : (i : Interval) → At i → Id Interval i left → ℕ
at i atL = λ _. zero
at i atR = λ _. suc zero

abbrev onlyL : At left → ℕ
onlyL x = at left x refl

abbrev other : At left
other = coe 1 0 (i. At (seg i)) atR

abbrev viaSeg : ℕ
viaSeg = onlyL other
