-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A nested `vnil` that wants the context's `n` to be `zero` is refused:
-- matches §12.2. What stands below on how such a match is compiled tells of an earlier compiler.)
-- `ju (var i)`: the nested pattern is at `Tm n`, a family at an index that is a variable of the CONTEXT and stands in a parameter of
-- the scrutinee's type. The motive ranges over the scrutinee alone, and what it does not range over the compiler does not touch:
-- `n` is pinned, and the inner match goes by index equations, which `var`'s own `{n}` solves (matches §13, θ). So the
-- context's entries at `n` fit in the cases: `keep`. (Renamed by the inner split, `n` left the motive at the pattern ill-typed.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

data Tm : ℕ → Type 0 where
  var : {n : ℕ} → Fin n → Tm n
  app : {n : ℕ} → Tm n → Tm n → Tm n
  lam : {n : ℕ} → Tm (suc n) → Tm n

data Vec : ℕ → Type 0 where
  vnil : Vec zero
  vcons : {n : ℕ} → ℕ → Vec n → Vec (suc n)

data M (A : Type 0) : Type 0 where
  no : M A
  ju : A → M A

abbrev isVar : (n : ℕ) → M (Tm n) → Bool
isVar n m = elim m [ no ↦ false | ju (var i) ↦ true | ju (app f a) ↦ false | ju (lam b) ↦ false ]

abbrev keep : (n : ℕ) → M (Tm n) → Tm n → Tm n
keep n m d = elim m [ no ↦ d | ju (var i) ↦ var i | ju (app f x) ↦ f | ju (lam t) ↦ lam t ]

abbrev tail : (n : ℕ) → Vec n → M (Vec (suc n)) → Vec n
tail n d m = elim m [ no ↦ d | ju (vcons x xs) ↦ xs ]

abbrev two : (n : ℕ) → Vec n → Vec (suc (suc n)) → Vec n
two n d v = elim v [ vcons x (vcons y ys) ↦ d ]

abbrev up : (n : ℕ) → Fin n → Fin (suc (suc n)) → Fin (suc n)
up n d i = elim i [ fz ↦ fs d | fs fz ↦ fs d | fs (fs j) ↦ fs j ]

abbrev «use» : Bool × Bool × Bool × Tm (suc zero) × Vec zero
«use» =
  ( isVar zero no
  , isVar (suc zero) (ju (var fz))
  , isVar zero (ju (lam (var fz)))
  , keep (suc zero) no (var fz)
  , tail zero vnil (ju (vcons zero vnil))
  )
