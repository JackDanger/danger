-- expect: accept
-- nf: r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Course-of-values recursion on the THIRD argument while the second, matched in every clause, is given a bare variable
-- from elsewhere. Split left to right the pair is taken apart first and the call is not structural ("but the call has
-- `q` there": a sibling field can be read only off a constructor form). A function refused so is tried
-- once more with the argument every call decreases on split first (matches §4.10): the whole pair is then the
-- hypothesis's parameter, and the call is structural.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

abbrev tag : Bool → ℕ
tag true = zero
tag false = suc zero

data P : Type 0 where
  pr : ℕ → Bool → P

abbrev g : P → P → ℕ → ℕ
g q (pr m b) zero = tag b
g q (pr m b) (suc zero) = tag b
g q (pr m b) (suc (suc n)) = g q q n

abbrev r : ℕ
r = g (pr zero true) (pr zero false) (suc (suc zero))
