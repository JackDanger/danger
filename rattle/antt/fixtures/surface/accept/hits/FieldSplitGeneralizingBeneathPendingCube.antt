-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A constructor split on a path constructor's FIELD beneath its pending cube (matches §6.5, cubes open
-- late) that generalizes a variable the eliminator's EARLIER methods' types mention free — here
-- the type parameter `A` and the argument `d : A`, pinned at the outer split (they stand in
-- `Q2 A`'s parameter) but generalized by the inner ℕ split. The type oracle keeps those earlier
-- methods as assumptions `m v̄` over the live variables their types are typed under, so the inner
-- motive reads them at the re-bound `A'`, `d'` as it reads lowering's real method terms; as bare
-- variables they stayed at `List A` and the motive was refused "not a type family the kernel
-- accepts". Cubical Agda accepts the twin.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A
data Q2 (A : Type 0) : Type 0 where
  q2 : ℕ → Q2 A
  l2 : (a b : ℕ) (i : 𝕀) → Q2 A [ i = 0 ↦ q2 a | i = 1 ↦ q2 b ]

abbrev f : (A : Type 0) (d : A) → Q2 A → List A
f A d (q2 x) = cons d nil
f A d (l2 zero b i) = cons d nil
f A d (l2 (suc m) b i) = cons d nil

abbrev t : List ℕ
t = f ℕ zero (l2 (suc zero) zero 0)
