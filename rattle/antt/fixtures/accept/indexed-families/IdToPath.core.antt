-- expect: accept
-- nf: onRefl
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The Id→Path half of the round trip between the identity family and the cubical path type
-- (docs/kernel/indexed-families.md: "the types are equivalent — CH §7.6 give the maps"): J at
-- the motive `λ b _. Path A a b` with the constant path as base case. It needs nothing but the
-- eliminator, and on refl it computes to the constant path exactly (`onRefl`'s normal form).
-- The Path→Id half transports refl along the path, i.e. coe at the indexed sort Id — the
-- formal coercion fcoe (fixtures/accept/indexed-families/PathToId.core.antt pins its normal form).

data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

idToPath : (A : Type 0) (a b : A) → Id A a b → Path A a b
idToPath = λ A a b p. elim Id {0} A a (λ b _. Path A a b) (⟨i⟩ a) b p

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

onRefl : Path ℕ zero zero
onRefl = idToPath ℕ zero zero refl
