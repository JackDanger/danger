-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A function of one clause of variables only, or `f = e`, never reaches the clause compiler: its `where` block is elaborated under
-- the binders its clause peels off the type (docs/elaborator/s4 §4.12, matches §9.7). Those may be the dimensions of an extension type
-- (`pp`) or be followed by a proof (`pf`), which a clause that is stated as an equation cannot have; nothing is stated of
-- such a clause, and the helpers' own clauses are checked where they stand. `aa` has no pattern at all and a bare `elim` for its body:
-- its cases are stated, and a helper's name means there what it means in the block.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev pp : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]
pp i = go true
  where
    go : Bool → ℕ
    go true = zero
    go false = zero

abbrev pf : (i : 𝕀) → [ i = 0 ] → ℕ
pf i = go true
  where
    go : Bool → ℕ
    go true = zero
    go false = zero

abbrev aa : Bool → ℕ
aa = elim [ true ↦ go true | false ↦ go false ]
  where
    go : Bool → ℕ
    go true = zero
    go false = suc zero
