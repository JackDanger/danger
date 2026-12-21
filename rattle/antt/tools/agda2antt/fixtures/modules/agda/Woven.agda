-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Named modules that cannot be antt modules.
module Woven where

open import Base

module First where
  a b c : ℕ
  a = one
  b = suc a
  c = suc b

between : ℕ
between = First.b

module Second where
  a b c : ℕ
  a = between
  b = suc a
  c = suc b

parts : ℕ → ℕ
parts n = plus a (plus b c)
  module parts where
  a b c : ℕ
  a = n
  b = suc n
  c = Second.c

data Tag : Set where
  Mark : Tag

module Mark where
  a b c : Tag
  a = Mark
  b = a
  c = b

parts-is : parts one ≡ plus three (plus two two)
parts-is = refl
