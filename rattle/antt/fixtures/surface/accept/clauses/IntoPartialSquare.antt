-- expect: accept
-- nf: corner
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Clauses whose result is a partially-bounded square, `(i j : 𝕀) → A [ i = 0 ↦ … ]`: since the
-- n-ary extension type (docs/kernel/extension-types.md) every boundary
-- shape is one Kan type, so the eliminator's motive may land in it and each clause's λ is checked
-- against the faces it has (s4 §4.3, §4.10 "Motive"). Before that former a partial boundary meant
-- a cubical subtype under the binders — a pretype, into which nothing eliminates (the twin shape
-- `(i j : 𝕀) → Bool → A [ i = 0 ↦ a ]`, a Π into a subtype, is still refused for that reason).
-- The pinned normal form applies such a square at a corner: extension application computes to
-- the clause's body there, the constant true.
data Bool : Type 0 where
  true false : Bool

abbrev constSquare : (A : Type 0) (a : A) → Bool → (i j : 𝕀) → A [ i = 0 ↦ a ]
constSquare A a true = λ i j. a
constSquare A a false = λ i j. a

-- one side given as a path: the square constant in i has it on i = 0 (and everywhere)
abbrev alongJ : (A : Type 0) (a b : A) (p : (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ b ]) → Bool
    → (i j : 𝕀) → A [ i = 0 ↦ p j ]
alongJ A a b p true = λ i j. p j
alongJ A a b p false = λ _ j. p j

abbrev corner : Bool
corner = alongJ Bool true true (λ j. constSquare Bool true true 1 j) false 1 0
