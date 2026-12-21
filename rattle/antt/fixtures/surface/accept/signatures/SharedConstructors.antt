-- expect: accept
-- nf: l3
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Constructor names shared between data types, end to end (docs/surface-syntax.md §2 `data`:
-- "Overloaded constructor names resolve by the type checked against"; docs/kernel/signatures.md
-- "Names"): List and Vec both declare `[]` and `◌∷◌`. In a pattern the scrutinee's type picks
-- the constructor, in a term the type checked against does; the kernel admits both declarations
-- (it addresses constructors by declaration and index) and its printer writes the shared names
-- by their sort — `List.◌∷◌`, `List.[]` — in the normal form pinned beside this file.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixr 5 ◌∷◌

data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

data Vec (A : Type 0) : ℕ → Type 0 where
  [] : Vec A zero
  ◌∷◌ : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev toList : {A : Type 0} {n : ℕ} → Vec A n → List A
toList [] = []
toList (x ∷ xs) = x ∷ toList xs

abbrev replicate : (A : Type 0) → (n : ℕ) → A → Vec A n
replicate A zero a = []
replicate A (suc n) a = a ∷ replicate A n a

abbrev v3 : Vec ℕ (suc (suc (suc zero)))
v3 = zero ∷ suc zero ∷ suc (suc zero) ∷ []

abbrev l3 : List ℕ
l3 = toList v3
