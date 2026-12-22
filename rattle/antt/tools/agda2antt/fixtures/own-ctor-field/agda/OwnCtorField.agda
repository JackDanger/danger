-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- See ../README.md: an own constructor of a named submodule against a later record's field and
-- against a hidden argument of its spelling, and a type under such an argument in its own declaration.
module OwnCtorField where

open import Base

module Sub where
  data T : Set where
    x y : T

record R : Set where
  field
    x : Sub.T
    c : Sub.x ≡ x

f : {x : Sub.T} → x ≡ Sub.x → ℕ
f p = zero

data W : Set where
  w : let U = W in {W : ℕ} → W ≡ zero → U
