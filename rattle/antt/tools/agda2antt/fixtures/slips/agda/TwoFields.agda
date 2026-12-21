-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Where-helpers and a with-function of ONE clause that call their parent back on TWO different
-- recursive fields of the clause's pattern. The converter prints them under the clause's 'where'
-- and names a hypothesis after each field called on: 'count (node (l → count′) (r → count′′))'.
module TwoFields where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree

-- two helpers, each on its own field (the right subtree counts twice, so that the two
-- hypotheses exchanged give another value)
count : Tree → ℕ
count leaf       = suc zero
count (node l r) = plus cl (plus cr cr)
  where
  cl : ℕ
  cl = count l
  cr : ℕ
  cr = count r

-- one helper on both fields, one call inside the other's argument
walk : Tree → ℕ → ℕ
walk leaf       a = a
walk (node l r) a = go
  where
  go : ℕ
  go = walk r (plus (walk l (suc a)) (walk l (suc a)))

t : Tree
t = node (node leaf leaf) leaf

count-it : count t ≡ suc (suc (suc (suc (suc zero))))
count-it = refl

walk-it : walk t zero ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
walk-it = refl

-- a field that no helper calls the parent on gets no hypothesis: only the right one is named
right : Tree → ℕ
right leaf       = zero
right (node l r) = suc rr
  where
  rr : ℕ
  rr = right r

right-it : right t ≡ suc zero
right-it = refl

-- a 'with' whose branches call the parent on different fields
isLeaf : Tree → Bool
isLeaf leaf       = true
isLeaf (node _ _) = false

spine : Tree → ℕ
spine leaf       = zero
spine (node l r) with isLeaf l
... | true  = suc (spine r)
... | false = suc (spine l)

spine-it : spine t ≡ suc (suc zero)
spine-it = refl

-- an indexed family one of whose constructors ends at a stuck application ('plus m n'): antt
-- makes the match by index equations, and each hypothesis takes the index, the field and one
-- equality for each
data D : ℕ → Set where
  dl : D zero
  da : {m n : ℕ} → D m → D n → D (plus m n)

size : {m : ℕ} → D m → ℕ
size dl       = zero
size (da f a) = suc both
  where
  sf : ℕ
  sf = size f
  both : ℕ
  both = plus sf (plus (size a) (size a))

d : D zero
d = da dl (da dl dl)

size-it : size d ≡ suc (suc (suc zero))
size-it = refl
