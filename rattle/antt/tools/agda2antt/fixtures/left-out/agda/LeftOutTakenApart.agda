-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --with-K --erasure #-}
-- A record argument that a clause matches inside is taken apart: the converter gives a private helper
-- the record's fields as arguments of its own (src/uncurry.rs). Not if the argument has a mark, which
-- the fields would not have: 'go' keeps its argument, with the hole.
module LeftOutTakenApart where
open import Base

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data One : Set where
  one : One

f : ℕ → ℕ
f n = go (zero , one)
  where
  go : (@0 p : Pair ℕ One) → ℕ
  go (a , one) = n

-- whole: no mark, and taken apart
f′ : ℕ → ℕ
f′ n = go (zero , one)
  where
  go : (p : Pair ℕ One) → ℕ
  go (a , one) = n
