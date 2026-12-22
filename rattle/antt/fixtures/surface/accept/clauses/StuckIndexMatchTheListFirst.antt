-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `g3`'s second argument has the type `length l ≤ zero`: an indexed family at a STUCK index (`length` does not compute on the variable `l`). Matched
-- first, its case of `sle` would stop at `suc m ≗ length l`, which no step takes, with the clash `suc n ≗ zero` behind it (matches §7.0).
-- Matching the LIST first makes the index compute in each case: at `nil` it is `zero`, and `zle`'s equations are solved and `sle`'s refuted; at `cons
-- x xs` it is `suc (length xs)`, and the absurd clause `g3 (cons x xs) p = elim p [ ]` refutes both constructors. (§4.8.)
data J : Type 0 where
  ja jb : J
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A
abbrev length : {A : Type 0} → List A → ℕ
length nil = zero
length (cons x xs) = suc (length xs)
infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  zle : {n : ℕ} → zero ≤ n
  sle : {m n : ℕ} → m ≤ n → suc m ≤ suc n

abbrev g3 : (l : List ℕ) → length l ≤ zero → J
g3 nil zle = ja
g3 (cons x xs) p = elim p [ ]
