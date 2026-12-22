-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A function ALL of whose clauses are absurd, of unlike lengths: the result type '¬ T a' is a
-- function type, so Agda lets the second clause take one more argument than the first. antt
-- wants every clause of one function to take the same arguments ('NotExactSplit: clause 2 of
-- T-not has 3 explicit argument patterns but clause 1 has 2').
-- Every clause is brought to the longest
-- clause's length; antt takes the third pattern through the unfolding of '¬ T a'.
module OnlyAbsurd where

open import Base

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

not : Bool → Bool
not true = false
not false = true

data ⊤ : Set where
  tt : ⊤

T : Bool → Set
T true = ⊤
T false = ⊥

T-not : ∀ a → T (not a) → ¬ T a
T-not true ()
T-not false _ ()

-- a use: from 'T (not true)', which is ⊥, anything
use : T (not true) → T true → ⊥
use p q = T-not true p q
