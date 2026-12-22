-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An `elim` that is not flat and is no split of the function is compiled from its own patterns and its scrutinee's type alone, so it
-- is one term wherever it stands (docs/elaborator/s4 §4.10, matches §12). Shown the leaf it stood at, it took no sibling fields beneath a match on
-- a higher inductive type and took them where nothing enclosed it, as in the check's second elaboration of the clause: two
-- eliminators, equal at every value and not convertible, and `f`'s FIRST clause, at the point constructor, was refused as
-- `ClauseNotConfirmed`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev f : S¹ → L → ℕ
f base q = elim q [ nil ↦ zero | cons a nil ↦ a | cons a (cons b _) ↦ b ]
f (loop i) q = elim q [ nil ↦ zero | cons a nil ↦ a | cons a (cons b _) ↦ b ]

abbrev «use» : ℕ
«use» = f base (cons (suc (suc zero)) (cons (suc (suc (suc zero))) nil))
