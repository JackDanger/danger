-- expect: accept
-- nf: five
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Canonicity at ℕ through the identity family (docs/kernel/indexed-families.md; kan-data.md
-- "Composition", the canonicity note): transporting a numeral with J along Path→Id of a path — an fcoe-headed
-- proof of Id, never refl — still computes to the numeral: J meets the outer fcoe and becomes
-- coe in the motive (here the constant ℕ, where coe is the identity), then the inner one, then
-- refl. Closed terms of ℕ stay numerals however much indexed structure they pass through; that
-- rests on the eliminator computing on all three value forms and on ℕ's own rules (structural
-- hcom on any tube, trivial coe), not on Cavallo–Harper's Thm 5.6(2), which assumes a tube
-- validity antt does not impose.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

pathToId : (A : Type 0) (a b : A) → Path A a b → Id A a b
pathToId = λ A a b p. coe 0 1 (i. Id A a (p @ i)) refl

subst : (A : Type 0) (P : A → Type 0) (a b : A) → Id A a b → P a → P b
subst = λ A P a b q pa. elim Id {0} A a (λ b _. P b) pa b q

-- a numeral transported along pathToId of a loop at ℕ in the constant family λ _. ℕ
five : ℕ
five = subst ℕ (λ _. ℕ) zero zero (pathToId ℕ zero zero (⟨_⟩ zero)) (suc (suc (suc (suc (suc zero)))))

-- and hcom at ℕ on a tube under an absurd cofibration is its cap's constructor (the component
-- is dropped), which the argument above relies on
absurdTube : (x : ℕ) → Path ℕ (hcom 0 1 ℕ [0 = 1 ↦ k. []] (suc zero)) (suc zero)
absurdTube = λ x. ⟨_⟩ suc zero
