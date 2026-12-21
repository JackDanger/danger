-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module Param2 (A B : Set) where

open import Base

data Either : Set where
  inl : A → Either
  inr : B → Either

record Both : Set where
  constructor both
  field
    l : A
    r : B

-- opened publicly: a module that applies this one sees o1 and o2 as second names of the fields
record Opened : Set where
  field
    o1 : A
    o2 : B

open Opened public

data Tag : A → Set where
  tag : (a : A) → B → Tag a

fromL : Either → B → B
fromL (inl a) b = b
fromL (inr b') b = b'

untag : {a : A} → Tag a → B
untag (tag a b) = b
