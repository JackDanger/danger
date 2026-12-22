-- expect: accept
-- nf: total
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `R.f`, a record's name qualifying one of its fields, is the field's PROJECTION FUNCTION
-- (docs/surface-syntax.md §2.2 "record": "`Monoid.ε` (no space: a qualified name) is the
-- projection function"; docs/elaborator/s4 §4.5, §4.9, Appendix B): an ordinary definition
-- over the record's parameters — implicit arguments of it, determined by the record argument
-- (s9 D8) — and the record, whose type for a later field projects the earlier fields it mentions
-- from that record argument. Generated and admitted with the record; usable wherever a function is.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

pub record Monoid {ℓ} (A : Type ℓ) : Type ℓ where
  infixl 7 ◌·◌
  pub ε : A
  pub ◌·◌ : A → A → A
  pub idl : (x : A) → Path A (ε · x) x

abbrev +-idl : (n : ℕ) → Path ℕ (zero + n) n
+-idl n = λ _. n

abbrev ℕ+ : Monoid ℕ
ℕ+ = record { ε = zero ; ◌·◌ = ◌+◌ ; idl = +-idl }

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where
  [] : List A
  ◌∷◌ : A → List A → List A

-- the parameter inferred from the record argument; a projected operator is used prefix
abbrev mconcat {ℓ} : {A : Type ℓ} → Monoid A → List A → A
mconcat M = elim [ [] ↦ Monoid.ε M | x ∷ (xs → r) ↦ Monoid.◌·◌ M x r ]

-- the parameter given by name; the function partially applied and passed on
abbrev fold : (ℕ → ℕ → ℕ) → ℕ → List ℕ → ℕ
fold c n = elim [ [] ↦ n | x ∷ (_ → r) ↦ c x r ]

abbrev sum : List ℕ → ℕ
sum = fold (Monoid.◌·◌ {A = ℕ} ℕ+) (Monoid.ε ℕ+)

-- a later field's projection function: its type mentions the earlier fields OF ITS ARGUMENT,
-- `Monoid.idl M x : Path A (Monoid.◌·◌ M (Monoid.ε M) x) x`
abbrev idl-of {ℓ} : {A : Type ℓ} (M : Monoid A) (x : A) → Path A (M.◌·◌ M.ε x) x
idl-of M x = Monoid.idl M x

-- a projection function has a type of its own: under an unannotated let
abbrev unit : ℕ
unit = let e = Monoid.ε in e ℕ+

abbrev two : ℕ
two = suc (suc zero)

abbrev total : ℕ
total = mconcat ℕ+ (two ∷ sum (two ∷ two ∷ []) ∷ unit ∷ idl-of ℕ+ two 0 ∷ [])
