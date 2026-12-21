-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An index may be implicit, or an instance argument, as a parameter may (spec §4.9, §4.11). It is left out or given by name, in a target as at any use. A motive binds it.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

infix 4 ◌≤◌

data ◌≤◌ : {n : ℕ} → Fin n → Fin n → Type 0 where
  lz : {n : ℕ} {j : Fin (suc n)} → fz ≤ j
  ls : {n : ℕ} {i j : Fin n} → i ≤ j → fs i ≤ fs j

le_refl : {n : ℕ} (i : Fin n) → i ≤ i
le_refl fz = lz
le_refl (fs i) = ls (le_refl i)

abbrev by_clauses : {n : ℕ} {i j : Fin n} → i ≤ j → ℕ
by_clauses lz = zero
by_clauses (ls p) = suc (by_clauses p)

abbrev by_elim : {n : ℕ} {i j : Fin n} → i ≤ j → ℕ
by_elim p = elim p as (λ n i j q. ℕ) [ lz ↦ zero | ls (q → h) ↦ suc h ]

abbrev one_step : {n : ℕ} (j : Fin (suc n)) → fs fz ≤ fs j
one_step j = ls lz

computes : {n : ℕ} (j : Fin (suc n)) → Id ℕ (by_clauses (one_step j)) (by_elim (one_step j))
computes j = refl

mutual
  data A (X : Type 0) : {n : ℕ} → Fin n → Type 0 where
    a : {n : ℕ} {i : Fin n} → X → B X i → A X i
  data B (X : Type 0) : {m : ℕ} → Fin m → Type 0 where
    b0 : B X {m = suc zero} fz
    b : {n : ℕ} {i : Fin n} → (ℕ → A X i) → B X (fs i)

data E : {n : ℕ} → Fin n → Type 0 where
  glue : {n : ℕ} (i : Fin n) (x : E i) (k : 𝕀) → E i [ k = 0 ↦ fcoe 0 1 (_. E i) x ]

record Pointed (X : Type 0) : Type 0 where
  point : X

instance at_zero : Pointed ℕ
at_zero = record { point = zero }

data At : ⦃p : Pointed ℕ⦄ → ℕ → Type 0 where
  here : ⦃p : Pointed ℕ⦄ → At ⦃p = p⦄ p.point
  there : At (suc zero)

is_there : At ⦃p = at_zero⦄ (suc zero)
is_there = there
