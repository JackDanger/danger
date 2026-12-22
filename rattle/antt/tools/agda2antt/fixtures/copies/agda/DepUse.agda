-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Applied at a λ that the copies' types apply: Agda shows them β-reduced.
module DepUse where

open import Base
open import DepParam ℕ (λ n → n ≡ n)

s : Sig
s = zero , refl

maps : (Sig → ℕ) → ℕ
maps f = f s

use : maps Sig.fst ≡ zero
use = refl

tr : Tree
tr = node zero refl leaf

p0 : Pointed zero zero
p0 = pt
