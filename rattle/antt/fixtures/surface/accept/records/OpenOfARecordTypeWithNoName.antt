-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §2.2 "A record type with no name" (open): `open t use x, y as z` brings the listed fields of the value `t`, whose
-- type is a record type with no name, into the block. A use of an opened name is the projection from `t`.
-- Such a type declares no fixity: an opened operator has the fixity that the block declares for the name.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

-- a parameter of the block, bare
mod _ (r : record { x : ℕ ; y : ℕ }) where
  open r use x, y as z

  abbrev first : ℕ
  first = x

  abbrev second : ℕ
  second = z

abbrev chk-first : Prim.Id ℕ (first (record { x = zero ; y = suc zero })) zero
chk-first = Prim.refl

abbrev chk-second : Prim.Id ℕ (second (record { x = zero ; y = suc zero })) (suc zero)
chk-second = Prim.refl

-- a later field's type means an earlier field: the opened names agree
mod _ (s : record { n : ℕ ; v : Vec ℕ n }) where
  open s use n, v

  abbrev same : Vec ℕ n
  same = v

-- an operator, with the block's own fixity line
mod _ (m : record { ◌·◌ : ℕ → ℕ → ℕ ; ε : ℕ }) where
  infixl 7 ◌·◌
  open m use ◌·◌, ε as unit

  abbrev thrice : ℕ → ℕ
  thrice a = a · a · a · unit

-- a definition, and a projection from one
abbrev pair : record { a : ℕ ; inner : record { b : ℕ } }
pair = record { a = zero ; inner = record { b = suc zero } }

open pair use a
open pair.inner use b

abbrev chk-a : Prim.Id ℕ a zero
chk-a = Prim.refl

abbrev chk-b : Prim.Id ℕ b (suc zero)
chk-b = Prim.refl

-- a term that is more than a name with projections: it is elaborated once, where the `open` stands
abbrev make : ℕ → record { c : ℕ ; d : ℕ }
make k = record { c = k ; d = suc k }

open make zero use c, d

abbrev chk-d : Prim.Id ℕ d (suc zero)
chk-d = Prim.refl
