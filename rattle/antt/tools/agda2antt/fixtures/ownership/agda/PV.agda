-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

open import Base

module PV (n : ℕ) where

data T : Set where
  one : ℕ → T
  two : ℕ → ℕ → T

snd : T → ℕ
snd (one a) = a
snd (two a b) = b
