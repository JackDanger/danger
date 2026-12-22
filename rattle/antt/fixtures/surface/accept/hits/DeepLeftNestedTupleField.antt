-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A path constructor whose FIELD is a tuple nested eleven deep on the left, taken apart by a
-- tuple pattern: however deep the nesting, each untupling must give the components their field's
-- place in the point world's order (matches §14, `Walker::untuple`). That place was once an
-- integer share of the gap after the field's stamp, quartered per level of left-nesting and gone
-- at the tenth untupling: a component took the stamp of the entry after it and debug builds (the
-- test suite's) stopped on `untuple`'s ordering assertion, while release builds admitted the file
-- with the right value.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool

data LT : Type 0 where
  pt : LT
  ln : (p : ((((((((((Bool × Bool) × ℕ) × ℕ) × Bool) × ℕ) × Bool) × ℕ) × Bool) × ℕ) × ℕ)) (i : 𝕀) → LT [ i = 0 ↦ pt | i = 1 ↦ pt ]

-- every clause returns its accumulator, as `ln`'s faces at `pt` require (the recursion
-- runs the clauses once per `suc` of component 3)
abbrev f : LT → ℕ → ℕ
f pt b = b
f (ln ((((((((((c0 , c1) , c2) , zero) , c4) , c5) , c6) , c7) , c8) , c9) , c10) i) b = b
f (ln ((((((((((c0 , c1) , c2) , suc a) , c4) , c5) , c6) , c7) , c8) , c9) , c10) i) b = f (ln ((((((((((c0 , c1) , c2) , a) , c4) , c5) , c6) , c7) , c8) , c9) , c10) i) b

abbrev t : (j : 𝕀) → ℕ
t j = f (ln ((((((((((false , true) , suc zero) , suc (suc zero)) , false) , zero) , true) , zero) , false) , zero) , zero) j) (suc zero)
