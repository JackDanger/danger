-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Beneath a path-constructor pattern, as beneath a point constructor's, a structural call supplies a component whose type
-- depends on the field recursed on: `p : Path ℕ (suc a) (suc a)` cannot stand beside `a`, so the split on the first
-- component re-binds `p`, and the call's `λ _. a` is read off where `p` stands in the pattern (matches §11;
-- lower.rs `read_off`). Guards against the last clause's call being
-- refused as not structural. t j = f (ln (2 , …) j) 0 = f (ln (1 , …) j) 1 = f (ln (0 , …) j) 2 = 2.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data LT : Type 0 where
  pt : ((n : ℕ) × ((i : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ])) → LT
  ln : (p : (n : ℕ) × ((i : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ])) (i : 𝕀) → LT [ i = 0 ↦ pt p | i = 1 ↦ pt p ]

abbrev f : LT → ℕ → ℕ
f (pt (zero , p)) b = b
f (pt (suc a , p)) b = f (pt (a , (λ _. a))) (suc b)
f (ln (zero , p) i) b = b
f (ln (suc a , p) i) b = f (ln (a , (λ _. a)) i) (suc b)

abbrev t : (j : 𝕀) → ℕ
t j = f (ln (suc (suc zero) , (λ _. suc (suc zero))) j) zero
