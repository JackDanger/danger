-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.ToEquivDep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv.Base
open import Cubical.Data.Nat.Base

b : ℕ
b = suc (suc (suc zero))

-- By recursion: 'pf b' computes to 'idIsEquiv ℕ', and 'pf n' at a variable n is stuck.
pf : ℕ → isEquiv (idfun ℕ)
pf zero = idIsEquiv ℕ
pf (suc n) = pf n
