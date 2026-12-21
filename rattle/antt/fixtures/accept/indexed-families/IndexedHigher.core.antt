-- expect: accept
-- nf: coeLp
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Total-space coercion on a constructor WITH a boundary at an indexed sort (docs/kernel/
-- kan-data.md "Coercion", rule 4; Cavallo–Harper Lemma 6.17): the constructor is rebuilt at the
-- target parameters and wrapped in the fcom s⇝r along the line of its own index — an fhcom
-- whose cap and tubes are each brought to the common index by an fcoe, the tubes being the
-- constructor's faces at each stage coerced the rest of the way. The family is an indexed
-- higher inductive type: a point and a loop at every index (a path constructor is written with
-- its parameters, a point constructor without).

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Z (A : Type 0) : ℕ → Type 0 where
  pt : (n : ℕ) → A → Z A n
  lp : (n : ℕ) (x : A) (i : 𝕀) → Z A n [i = 0 ↦ pt n x | i = 1 ↦ pt n x]

coeLp : (B : 𝕀 → Type 0) (k : ℕ) (x : B 0) (j : 𝕀) → Z (B 1) k
coeLp = λ B k x (j : 𝕀). coe 0 1 (z. Z (B z) k) (lp (B 0) k x j)
