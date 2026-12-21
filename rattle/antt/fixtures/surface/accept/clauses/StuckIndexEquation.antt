-- expect: accept
-- nf: k1
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A match on an indexed family at an index that is no variable has index equations. One that no step takes, here `zero ≗ n + zero`, a constructor
-- against a stuck application, with neither side a variable and no deletion, refuses the match (matches §7.0, §7.8), in a clause, in a case of an
-- `elim` expression and in a bare `elim` alike: reject/clauses/ClauseUnderStuckIndexEquation, ElimCaseUnderStuckIndexEquation,
-- TailElimUnderStuckIndexEquation. This is what to write: the match made at a VARIABLE index, in a helper BY CLAUSES that takes the index, the value
-- at it, and the equation. (A local
-- `elim` solves nothing that is in scope, §12.2.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

data IsZ : ℕ → Type 0 where
  isz : IsZ zero

abbrev at : (n j : ℕ) → IsZ j → Id ℕ j (n + zero) → ℕ
at n j isz e = suc n

abbrev k : (n : ℕ) → IsZ (n + zero) → ℕ
k n z = at n (n + zero) z refl

abbrev k1 : ℕ
k1 = k zero isz
