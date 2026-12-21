-- expect: accept
-- nf: all
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A SECTION of a constructor of one admitted data type, and a constructor in OPERATOR form short
-- of its fields, where no type is expected (docs/elaborator/s4 §4.5 "head a constructor set",
-- §2.4 sections: a constructor acts as a
-- function of its fields): both go through the constructor's FUNCTION form — its η-expansion
-- ascribed with the Π it states over its fields, the data type's parameters metavariables the
-- operands decide — so the section's open places have the fields' types and the operator's
-- operands apply as a function's arguments; checked against a type not yet determined, both
-- take the mode switch the prefix form takes. Before, each of `c2`, `s1`–`s6` and `c3` below was
-- `CannotInfer` ("a constructor takes its data type from the type it is checked against" /
-- "write it prefix" / "takes its type from the type expected here").
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A
infixr 5 ◌∷◌

abbrev length : {A : Type 0} → List A → ℕ
length [] = zero
length (x ∷ xs) = suc (length xs)

-- a constructor with more explicit fields than its operator has places
infix 6 ◌⊞◌
data W : Type 0 where
  ◌⊞◌ : ℕ → ℕ → ℕ → W

abbrev third : W → ℕ
third w = elim w [ ◌⊞◌ a b c ↦ c ]

-- operator form short of its fields, synthesized: `zero ⊞ zero : ℕ → W`
abbrev c2 : ℕ
c2 = let g = zero ⊞ suc zero in third (g (suc (suc zero)))

-- a section under an unannotated let: `(zero ∷◌) : List ℕ → List ℕ`, A decided by the operand
abbrev s1 : ℕ
s1 = let h = (zero ∷◌) in length (h (zero ∷ []))

-- the element place open: `(◌∷ []) : ?A → List ?A`, A decided by the later argument
abbrev s2 : ℕ
s2 = let h = (◌∷ []) in length (h zero)

-- a section applied in place
abbrev s3 : ℕ
s3 = length ((zero ∷◌) (suc zero ∷ []))

-- CHECKED against a type not yet determined (`keep`'s `T`, decided only after the argument):
-- a section, and an operator form short of its fields, state their own type there and take the
-- mode switch, as the prefix form does (`keep (◌∷◌ zero) …`)
abbrev keep : {T : Type 0} → T → T
keep t = t

abbrev s4 : ℕ
s4 = length (keep (zero ∷◌) [])

abbrev s5 : ℕ
s5 = length (keep (◌∷ []) (suc zero))

-- … also for a type with parameters (base refused `keep (zero ⊠ zero)` while admitting the
-- prefix spelling)
infix 6 ◌⊠◌
data P (A : Type 0) : Type 0 where
  ◌⊠◌ : A → A → ℕ → P A

abbrev pthird : {A : Type 0} → P A → ℕ
pthird p = elim p [ ◌⊠◌ a b c ↦ c ]

abbrev c3 : ℕ
c3 = pthird (keep (zero ⊠ zero) (suc zero))

-- … and beneath the binders of an expected function type that ends undetermined, a section
-- still short of the fields after its places (`(zero ⊠◌)` under `apply`: one binder peeled, one
-- field to go) takes the same mode switch
abbrev apply : {A B : Type 0} → (A → B) → A → B
apply f x = f x

abbrev s6 : ℕ
s6 = let r = apply (zero ⊠◌) (suc zero) in pthird (r (suc (suc zero)))

abbrev all : ℕ
all = c2 + s1 + s2 + s3 + s4 + s5 + c3 + s6
