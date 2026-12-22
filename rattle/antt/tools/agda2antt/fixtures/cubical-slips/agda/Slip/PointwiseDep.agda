-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.PointwiseDep where

open import Cubical.Data.Nat.Base

-- A definition 'pointwise' in a submodule called 'f': the converter spells it 'f-pointwise'.
module f where
  pointwise : ℕ → ℕ
  pointwise _ = suc (suc (suc (suc (suc zero))))
