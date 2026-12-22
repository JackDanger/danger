-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module UV2 where

open import Base
import PV
open PV (suc (suc zero)) using (one; snd)

t : ℕ
t = snd (one zero)

t-is : t ≡ zero
t-is = refl

-- the original's OTHER constructor, written in this module after the open and at the type that
-- the copy stands for: reflection shows its term with the ORIGINAL's one parameter first
w : PV.T (suc (suc zero))
w = PV.two zero (suc zero)
