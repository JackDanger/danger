-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A constructor with two recursive fields: its method takes an induction hypothesis for each.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Empty : Type 0 where

data Unit : Type 0 where
  tt : Unit

data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

IsZero : ℕ → Type 0
IsZero = λ k. elim ℕ {1} (λ _. Type 0) Unit (λ _ _. Empty) k

data M3 : Type 0 where
  leaf3 : M3
  node3 : M3 → M3 → M3

size : M3 → ℕ
size = λ t. elim M3 {0} (λ _. ℕ) zero (λ l hl r hr. suc hl) t
