-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A variable of a record type that a LATER match in the same clause refines. Agda stores it as
-- the record's constructor pattern, a bound variable and a dot: 'ctx {o = (g , .z)} (step {.g} d)'.
-- antt has no such patterns: the converter writes the one variable o and reads g as o's field.
module RecordDot where

open import Base

record Pair (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

record Sig : Set₁ where
  field
    Con : Set
    Tm  : Con → Set
    z   : {g : Con} → Tm g

data Tag : Set where
  one two : Tag

module _ (M : Sig) where
  private module M = Sig M

  -- the type of the second index is computed from the first
  Out : Tag → Set
  Out one = M.Con
  Out two = Pair M.Con M.Tm

  data Rel : (r : Tag) → Out r → Set where
    base : {g : M.Con} → Rel one g
    step : {g : M.Con} → Rel one g → Rel two (g , M.z)

  -- Rel's second index is a VARIABLE o in the types of ctx and con
  ctx : {o : Pair M.Con M.Tm} → Rel two o → Rel one (Pair.fst o)
  ctx (step d) = d

  con : {o : Pair M.Con M.Tm} → Rel two o → M.Con
  con {o} (step d) = Pair.fst o

nat : Sig
nat = record { Con = ℕ ; Tm = λ _ → ℕ ; z = zero }

con-is : con nat (step (base {g = suc zero})) ≡ suc zero
con-is = refl
