-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The constructor proves a lemma that restates its type.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data T : ℕ → Type 0 where
  pt : (n : ℕ) → T n
  e : (a b : ℕ) (q : Path ℕ a b) (x : T a) (y : T b) → Path (T b) (fcoe 0 1 (i. T (q i)) x) y

restated : (a b : ℕ) (q : Path ℕ a b) (x : T a) (y : T b) → Path (T b) (fcoe 0 1 (i. T (q i)) x) y
restated a b q x y = e a b q x y
