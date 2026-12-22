-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A `mutual` function block whose members carry a pair through every clause (
-- matches §8.1 as built, "placement", and matches §11.9): the block's members share eliminators rooted at each
-- member's first match on one of its own arguments, so in a mutual block that match is made
-- FIRST and the tuples every clause writes are taken apart beneath it (elsewhere they are taken
-- apart on the spot, above the first match). The sibling call `dod o (b , a)` therefore passes
-- the pair whole, as the shared hypothesis takes it. Guards against a refusal of such blocks
-- with the tuples' node above the root.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mutual
  data Ev : Type 0 where
    ez : Ev
    es : Od → Ev
  data Od : Type 0 where
    os : Ev → Od

abbrev mutual
  de : Ev → ℕ × ℕ → ℕ
  de ez (a , b)     = a
  de (es o) (a , b) = dod o (b , a)
  dod : Od → ℕ × ℕ → ℕ
  dod (os e) (a , b) = suc (de e (a , b))

-- … and a block whose data signature is PARAMETRIZED by the pair: the sibling call writes the
-- tuple back at the parameter position, where it is checked against the parameter's type (a
-- tuple literal has no type of its own to synthesize)
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

mutual
  data PE (p : ℕ × ℕ) : Type 0 where
    pez : PE p
    pes : PO p → PE p
  data PO (p : ℕ × ℕ) : Type 0 where
    pos : PE p → PO p

abbrev mutual
  ge : (p : ℕ × ℕ) → PE p → ℕ
  ge (a , b) pez     = a
  ge (a , b) (pes o) = go (a , b) o + b
  go : (p : ℕ × ℕ) → PO p → ℕ
  go (a , b) (pos e) = suc (ge (a , b) e)

-- de (es (os (es (os ez)))) (1 , 2) = dod … (2 , 1) = suc (de … (2 , 1)) = suc (dod … (1 , 2))
--   = suc (suc (de ez (1 , 2))) = suc (suc 1) = 3;  ge (1 , 2) (pes (pos pez)) = suc 1 + 2 = 4   →  7
abbrev t : ℕ
t = de (es (os (es (os ez)))) (suc zero , suc (suc zero)) + ge (suc zero , suc (suc zero)) (pes (pos pez))
