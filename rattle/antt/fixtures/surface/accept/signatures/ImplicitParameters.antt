-- expect: accept
-- nf: found
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Implicit PARAMETERS of data and record declarations (docs/elaborator/s4 §4.9, §4.11, as built):
-- `data Elem {A : Type 0} (x : A) : List A → Type 0` makes `A` an implicit argument of the type
-- former, inserted as a metavariable at `Elem x xs` and solved from `x`'s type — it must be
-- DETERMINED by a later parameter's or an index's type, checked at the declaration like a
-- signature's implicit (§4.11). In a constructor's target the implicit parameter may be left out
-- (`Elem x (x ∷ xs)`) or written by name (`Elem {A = A} x xs`); constructors never take the
-- parameters anyway. A record's implicit parameter is likewise an implicit of `R` and of `R.f`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

data Elem {A : Type 0} (x : A) : List A → Type 0 where
  here : (xs : List A) → Elem x (x ∷ xs)
  there : (y : A) (xs : List A) → Elem {A = A} x xs → Elem x (y ∷ xs)

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

pub record Pointed {A : Type 0} (a : A) : Type 0 where
  pub pt : A
  pub eq : Path A pt a

-- uses: the parameter inferred at the type former, given by name, and through `R.f`
abbrev two : ℕ
two = suc (suc zero)

abbrev inTail : Elem two (zero ∷ two ∷ [])
inTail = there zero (two ∷ []) (here [])

abbrev named : Elem {A = ℕ} zero (zero ∷ [])
named = here []

abbrev index : {A : Type 0} {x : A} {xs : List A} → Elem x xs → ℕ
index = elim [ here _ ↦ zero | there _ _ (_ → r) ↦ suc r ]

abbrev p2 : Pointed two
p2 = record { pt = two ; eq = λ _. two }

abbrev found : List ℕ
found = index inTail ∷ index named ∷ Pointed.pt p2 ∷ []
