-- expect: accept
-- nf: three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (Both `elim`s have their motive written, the index being a variable in scope: matches §12.2;
-- a stated limit of matches. The scrutinee's type is still read through the solved implicit.)
-- An `elim` expression (and one on a `let`-bound value) whose scrutinee's type INDEX is a solved
-- implicit — `idv xs : Vec ℕ (?n …)` with ?n solved to the bound n: the clause compiler must see
-- the variable through the solved metavariable, which is a glued head to the evaluator like a
-- definition (docs/elaborator/s5-metavariables.md §5.9 "Solved metavariables are glued"; a first
-- version read the glued node as "not a variable" and refused these).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev idv : {n : ℕ} → Vec ℕ n → Vec ℕ n
idv xs = xs

abbrev len : {n : ℕ} → Vec ℕ n → ℕ
len xs = elim (idv xs) as (λ _ _. ℕ) [ nil ↦ zero | cons x (ys → h) ↦ suc h ]

abbrev len' : {n : ℕ} → Vec ℕ n → ℕ
len' xs = let ys : Vec ℕ _ = idv xs in elim ys as (λ _ _. ℕ) [ nil ↦ zero | cons x (zs → h) ↦ suc h ]

abbrev three : ℕ
three = len (cons (suc zero) (cons zero (cons zero nil)))
