-- expect: accept
-- nf: six
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §2.2 "record" (open): `open t use f, g as h` brings block-scoped names for the listed
-- fields of one record VALUE t, carrying the fixities the record's body declared for them (an explicit using list for one record value; glob open stays out). A use of
-- an opened name is the projection from the opened value: `x · r` below is exactly `M.◌·◌ x r`, so the
-- opened operator is written INFIX with the body's `infixl 7`, where Monoid.antt (this directory) had to write
-- the projection prefix, `M.◌·◌ x r`. Also shown: a renamed item (`ε as unit`), an open inside a
-- `mod _` over a record-typed parameter, an open of a projection chain `P.mon`, and that a later binder
-- may shadow an opened name as it shadows anything. The pinned normal form is Monoid.antt's six, computed
-- through the opened names.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev +-assoc : (m n k : ℕ) → Path ℕ ((m + n) + k) (m + (n + k))
+-assoc = elim [ zero ↦ λ n k _. n + k | suc (m → h) ↦ λ n k i. suc (h n k i) ]

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where
  [] : List A
  ◌∷◌ : A → List A → List A

pub record Monoid {ℓ} (A : Type ℓ) : Type ℓ where
  infixl 7 ◌·◌
  pub ε : A
  pub ◌·◌ : A → A → A
  pub assoc : (x y z : A) → Path A ((x · y) · z) (x · (y · z))

abbrev ℕ+ : Monoid ℕ
ℕ+ = record { ε = zero; ◌·◌ = ◌+◌; assoc = +-assoc }

-- over a record-typed module parameter: the operator infix, a field renamed
mod _ {ℓ} {A : Type ℓ} (M : Monoid A) where
  open M use ◌·◌, ε as unit, assoc

  abbrev mconcat : List A → A
  mconcat = elim [ [] ↦ unit | x ∷ (xs → r) ↦ x · r ]

  -- the opened operator's fixity is the body's infixl 7: `x · y · z` is `(x · y) · z`
  abbrev reassoc : (x y z : A) → Path A (x · y · z) (x · (y · z))
  reassoc x y z = assoc x y z

  -- a binder named like an opened name shadows it, as it would shadow a definition
  abbrev shadow : A → A
  shadow unit = unit

-- a record holding a monoid: open through a projection chain
pub record Pointed {ℓ} (A : Type ℓ) : Type ℓ where
  pub mon : Monoid A
  pub pt : A

mod _ {ℓ} {A : Type ℓ} (P : Pointed A) where
  open P.mon use ◌·◌

  abbrev twice : A
  twice = P.pt · P.pt

abbrev ℕ+1 : Pointed ℕ
ℕ+1 = record { mon = ℕ+; pt = suc zero }

abbrev one : ℕ
one = suc zero

abbrev six : ℕ
six = mconcat ℕ+ (one ∷ twice ℕ+1 ∷ (one + twice ℕ+1) ∷ [])
