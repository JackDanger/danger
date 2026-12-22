-- expect: accept
-- nf: transported
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Canonicity at ℕ through an indexed family (docs/kernel/indexed-families.md: "Canonicity at ℕ, 𝔹
-- and every plain sort … is unaffected … eliminating out of fcoe/fhcom into ℕ computes").
-- A coercion beneath a Π lands, when applied, at the indexed sort `Vec ℕ –`; there it is the
-- formal coercion fcoe (after tcoe through vnil — Cavallo–Harper Fig. 8), a VALUE even along this
-- constant index line; the eliminator consumes it by coe in the motive (Fig. 9), and the motive
-- being the closed sort ℕ, that coe is the identity: the whole closed term is the numeral zero.
-- Before coe at indexed sorts landed the inner coercion was stuck and this was not a numeral.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

len : (n : ℕ) → Vec ℕ n → ℕ
len = λ n v. elim Vec {0} ℕ (λ _ _. ℕ) zero (λ m x xs ih. suc ih) n v

along : (p : Path ℕ zero zero) → (Vec ℕ (p @ 0) → ℕ) → Vec ℕ (p @ 1) → ℕ
along = λ p g. coe 0 1 (i. Vec ℕ (p @ i) → ℕ) g

transported : ℕ
transported = along (⟨i⟩ zero) (len zero) vnil
