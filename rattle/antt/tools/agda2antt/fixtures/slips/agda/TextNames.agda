-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Names the converter writes as TEXT (a record pattern's binder r, a where-helper's hypothesis
-- f′, an elim case's hypothesis hᴰ, the e of a let) against IMPORTED names spelled like them, and
-- against an own constructor: the import is printed qualified, or the written name is primed
-- past it (the hypothesis past the constructor, the let past an argument rendered before it).
-- Every equation below states Agda's value; the captured text gave another.
module TextNames where

open import Base
open import TextNamesDep

-- a record pattern prints one binder 'r'; the right-hand sides mean the IMPORTED r
k : R → R
k (mk a b) = r

k-it : R.a (k (mk (suc zero) zero)) ≡ zero
k-it = refl

-- a where-helper that calls its parent back (the clause names the hypothesis f′) and uses
-- the IMPORTED f′
f : ℕ → ℕ
f zero = zero
f (suc n) = go zero
  where
  go : ℕ → ℕ
  go m = plus f′ (f n)

f-it : f (suc zero) ≡ suc (suc (suc zero))
f-it = refl

-- recursion through a function-space field becomes one 'elim' with the hypothesis hᴰ; the body
-- uses the IMPORTED hᴰ
data Tree : Set where
  leaf : Tree
  node : (ℕ → Tree) → Tree

size : Tree → ℕ
size leaf = zero
size (node h) = plus (hᴰ zero) (size (h zero))

size-it : size (node (λ _ → leaf)) ≡ suc (suc (suc zero))
size-it = refl

-- the hypothesis of g's where-helper would be g′: an own CONSTRUCTOR is spelled so
data T : Set where
  g′ : T
  o′ : T

pick : T → T → T
pick a b = b

g : ℕ → T
g zero = o′
g (suc n) = go zero
  where
  go : ℕ → T
  go m = pick (g n) g′

g-it : g (suc zero) ≡ g′
g-it = refl

-- for an applied pattern λ (here through an INLINE'd case function) the converter writes
-- 'let e = … in' around arguments it has already rendered; the first argument is the IMPORTED
-- e, so the let is primed past it ('let e′ = plus e e in (elim e […])')
case2 : ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ
case2 a b h = h a b
{-# INLINE case2 #-}

l : ℕ
l = case2 e (plus e e) (λ { zero b → b ; (suc a) b → a })

l-it : l ≡ zero
l-it = refl
