-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The honest twin of reject/indexed-families/IndexUnderCofibration.core.antt. Index matching is
-- conversion (docs/kernel/signatures.md, CH's introduction rule), and conversion runs under the
-- CURRENT cofibration theory: under i = 0 the index `p @ i` is `a`, so refl : Id A a (p @ i)
-- checks there — as a partial element on that face only; under the disjunction i = 0 ∨ i = 1 for a
-- LOOP p : Path A a a it checks in each branch (docs/soundness-ledger.md I9: "conversion under a
-- disjunctive theory is conversion in every branch"; docs/kernel/cubical.md: a premise under a
-- disjunctive hypothesis is checked once per clause). Neither gives a total element —
-- reject/indexed-families/SystemOfReflsNotTotal.core.antt — and J applied under the face computes
-- there, because on i = 0 the partial proof IS refl.
data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

onFace : (A : Type 0) (a b : A) (p : Path A a b) (i : 𝕀) → [i = 0] → Id A a (p @ i)
onFace = λ A a b p (i : 𝕀). λ [i = 0]. refl

onBoundary : (A : Type 0) (a : A) (p : Path A a a) (i : 𝕀) → [(i = 0) ∨ (i = 1)] → Id A a (p @ i)
onBoundary = λ A a p (i : 𝕀). λ [(i = 0) ∨ (i = 1)]. refl

-- J under the face computes there
useIt : (A : Type 0) (a b : A) (p : Path A a b) (P : A → Type 0) (i : 𝕀) → [i = 0] → P a → P (p @ i)
useIt = λ A a b p P (i : 𝕀). λ [i = 0]. λ pa.
  elim Id {0} A a (λ c _. P c) pa (p @ i) (onFace A a b p i *)

useIt-β : (A : Type 0) (a b : A) (p : Path A a b) (P : A → Type 0) (i : 𝕀) → [i = 0] → (pa : P a)
        → Path (P a) (useIt A a b p P i * pa) pa
useIt-β = λ A a b p P (i : 𝕀). λ [i = 0]. λ pa. ⟨_⟩ pa
