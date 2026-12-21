-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- names for TextNames to import: each is spelled like a name the converter writes as text
module TextNamesDep where

open import Base

record R : Set where
  constructor mk
  field
    a : ℕ
    b : ℕ

-- like the binder of a record pattern
r : R
r = mk zero zero

plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

-- like the named hypothesis of f's where-helper, and of size's recursive field
f′ : ℕ
f′ = suc (suc (suc zero))

hᴰ : ℕ → ℕ
hᴰ n = suc (suc (suc n))

-- like the name of the 'let' that an applied pattern λ writes
e : ℕ
e = suc zero
