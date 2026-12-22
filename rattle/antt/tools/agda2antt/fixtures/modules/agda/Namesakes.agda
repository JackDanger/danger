-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Names that are spelled like a module, or like the antt library.
module Namesakes where

open import Base

T : ℕ
T = two

module N where
  record R : Set where
    field
      N k : ℕ

  p : R
  p = record { N = T ; k = one }

  agda2antt-modules : ℕ
  agda2antt-modules = R.N p

module T where
  x y z : ℕ
  x = one
  y = suc x
  z = suc y

u : ℕ
u = suc N.agda2antt-modules
