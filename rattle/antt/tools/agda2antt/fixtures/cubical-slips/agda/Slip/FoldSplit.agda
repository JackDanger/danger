-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.FoldSplit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base

both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = f n + g n

-- A function split over a pair whose clauses also hold a twice-used pattern-matching λ. The
-- converter renders such a declaration more than once, to decide which λs to fold, and the
-- split's helper must be 's-split' each time: an earlier rendering's helper is not a name that
-- is taken.
s : (x : Σ ℕ (λ _ → ℕ)) → ℕ → ℕ
s (zero , b) n = zero
s (suc a , b) n = both (λ { zero → n ; (suc m) → m }) (λ { zero → n ; (suc m) → m }) n

-- The λ at 2 is 1, and 1 + 1 is 2.
test-s : s (suc zero , zero) (suc (suc zero)) ≡ suc (suc zero)
test-s = refl
