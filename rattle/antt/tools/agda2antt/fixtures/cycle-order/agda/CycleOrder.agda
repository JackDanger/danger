-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- 'go' and its where-helpers are one cycle that the converter keeps as holes, and 'typed's type
-- names its sibling 'mid': see ../README.md.
module CycleOrder where

open import Base

pick : (m : ℕ) → m ≡ m → ℕ
pick m _ = m

go : ℕ → ℕ → ℕ
go zero          n = n
go (suc zero)    n = n
go (suc (suc f)) n = step
  where
  mid : ℕ
  mid = go f n

  typed : mid ≡ mid
  typed = refl

  step : ℕ
  step = pick mid typed
