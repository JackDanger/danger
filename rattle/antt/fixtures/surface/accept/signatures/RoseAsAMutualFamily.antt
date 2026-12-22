-- expect: accept
-- nf: forest
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- What antt's refusal of `node : A → List (Rose A) → Rose A` says to write instead
-- (fixtures/surface/reject/signatures/NestedRecursionNamesTheRemedy.antt): `Forest`, a copy of
-- `List` for `Rose`, in one `mutual` block with `Rose`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where
  [] : List A
  ◌∷◌ : A → List A → List A

mutual
  data Rose {ℓ} (A : Type ℓ) : Type ℓ where
    node : A → Forest A → Rose A
  data Forest {ℓ} (A : Type ℓ) : Type ℓ where
    fnil : Forest A
    fcons : Rose A → Forest A → Forest A

abbrev toList {ℓ} : {A : Type ℓ} → Forest A → List (Rose A)
toList fnil = []
toList (fcons t ts) = t ∷ toList ts

abbrev forest : List (Rose ℕ)
forest = toList (fcons (node zero fnil) (fcons (node (suc zero) fnil) fnil))
