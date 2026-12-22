-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Where-helpers that no function above them calls: one used only by a helper of a helper ('ih' in
-- 'tri'), or only by a sibling whose clauses bind a variable of their own ('at-head' in 'dbl').
-- The converter finds such a helper's clause through the helper that calls it.
module DeepHelpers where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

-- 'ih' is used only by 'go', a helper of the helper 'h'
tri : ℕ → ℕ
tri zero    = zero
tri (suc k) = h
  where
  ih : ℕ
  ih = tri k
  h : ℕ
  h = go (suc k)
    where
    go : ℕ → ℕ
    go x = plus x ih

tri-it : tri (suc (suc (suc zero))) ≡ suc (suc (suc (suc (suc (suc zero)))))
tri-it = refl

-- 'at-head' is used only by its sibling 'entry', whose clauses bind a variable of their own
dbl : ℕ → ℕ
dbl zero    = zero
dbl (suc k) = entry (suc zero) true
  where
  ih : ℕ
  ih = dbl k
  at-head : ℕ
  at-head = suc (suc ih)
  entry : ℕ → Bool → ℕ
  entry x true  = at-head
  entry x false = plus x ih

dbl-it : dbl (suc (suc zero)) ≡ suc (suc (suc (suc zero)))
dbl-it = refl
