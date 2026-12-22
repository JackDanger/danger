-- expect: accept
-- nf: s
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An `elim` inside a clause body, matching a pattern variable: a recursive call in a case
-- resolves through the enclosing CLAUSE's split (here `m + k` is m's hypothesis at k), never
-- through the `elim`, which is a local eliminator (s4 §4.10 as built).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = elim n [ zero ↦ suc m | suc k ↦ suc (suc (m + k)) ]

abbrev s : ℕ
s = suc (suc zero) + suc (suc zero)
