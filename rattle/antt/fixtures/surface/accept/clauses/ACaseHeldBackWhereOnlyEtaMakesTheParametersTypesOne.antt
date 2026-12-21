-- expect: accept
-- nf: test
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- As `ACaseHeldBackForALaterMembersCase`, but no unfolding takes the other argument out of the parameter's written type: `Fam w` and the signature's `Fam tt` are one
-- only by η at a record without fields (matches §11).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

record Wr : Type 0 where

abbrev tt : Wr
tt = record { }

data Fam (u : Wr) : Type 0 where
  mkF : Fam u

mutual
  data NodeH (x : Fam tt) : Type 0 where
    lf : ℕ → NodeH x
  data ChainH (x : Fam tt) : Type 0 where
    cc : NodeH x → ChainH x
    lk : (k : ℕ) (i : 𝕀) → ChainH x [ i = 0 ↦ cc (lf k) | i = 1 ↦ cc (lf k) ]

abbrev mutual
  fb : (w : Wr) → (x : Fam w) → ChainH x → ℕ → ℕ
  fb w x (cc n) y = fa w x n y
  fb w x (lk k i) y = add k y
  fa : (w : Wr) → (x : Fam w) → NodeH x → ℕ → ℕ
  fa w x (lf k) y = add k y

abbrev test : ℕ
test = add (fb tt mkF (lk (suc zero) 0) (suc zero)) (fb tt mkF (cc (lf zero)) (suc (suc zero)))
