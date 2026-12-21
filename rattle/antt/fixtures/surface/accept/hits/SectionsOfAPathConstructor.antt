-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A section of a path constructor in operator form, with implicit fields between its places.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Eq {A : Type 0} (x : A) : A → Type 0 where
  rf : Eq x x

data V : ℕ → Type 0 where
  v : (n : ℕ) → V n

data S (A : Type 0) : Type 0 where
  pt : A → ℕ → S A
  ◌~◌ :
      {n : ℕ} (x : V n) {m : ℕ} (y : V m) (a : A) (i : 𝕀) → S A [ i = 0 ↦ pt a n | i = 1 ↦ pt a m ]

infix 5 ◌~◌
abbrev f : (x : V (suc zero)) (a : ℕ) → Path (S ℕ) (pt a (suc zero)) (pt a zero)
f = (◌~ v zero)

abbrev g : (y : V (suc zero)) (a : ℕ) → Path (S ℕ) (pt a zero) (pt a (suc zero))
g = (v zero ~◌)

pf : (x : V (suc zero)) (a : ℕ) (i : 𝕀) → Eq {A = S ℕ} (f x a i) (◌~◌ x (v zero) a i)
pf x a i = rf

pg : (x : V (suc zero)) (a : ℕ) (i : 𝕀) → Eq {A = S ℕ} (g x a i) (◌~◌ (v zero) x a i)
pg x a i = rf
