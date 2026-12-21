-- expect: accept
-- nf: two
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The definitions the elaborator derives for every unindexed data type (spec s6 §6.7, names of
-- Appendix B) are referable as `ℕ.no_confusion`, `ℕ.ap_suc`, … (read-only, like a record's
-- projection functions): injectivity and disjointness of constructors follow from the
-- eliminator alone, and `no_confusion` computes on `refl` — so `two` below reduces.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev suc-injective : (m n : ℕ) → Id {0} ℕ (suc m) (suc n) → Id {0} ℕ m n
suc-injective m n e = ℕ.no_confusion {0} (Id {0} ℕ m n) (suc m) (suc n) e (λ e₁ α. e₁)

abbrev zero-not-suc : (n : ℕ) → Id {0} ℕ zero (suc n) → (R : Type 0) → R
zero-not-suc n e R = ℕ.no_confusion {0} R zero (suc n) e

-- the congruence the diagonal case is stated against
abbrev suc-cong : (m n : ℕ) → Id {0} ℕ m n → Id {0} ℕ (suc m) (suc n)
suc-cong = ℕ.ap_suc

-- computation: on refl the injectivity proof is refl, so transporting along it is the identity
abbrev two : ℕ
two = tr {0, 0} ℕ (suc zero) (λ k. ℕ) (suc zero) (suc-injective (suc zero) (suc zero) refl) (suc (suc zero))
