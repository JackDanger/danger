-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module WP where

open import Base
import PV

pl : ℕ
pl = let f : PV.T (suc zero) → ℕ
         f = λ { (PV.one a) → a ; (PV.two a b) → b }
     in f (PV.two zero (suc zero))
