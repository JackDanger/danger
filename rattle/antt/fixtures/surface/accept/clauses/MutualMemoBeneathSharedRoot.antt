-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A `mutual` function block one of whose members recurses two deep on a later argument beneath
-- the block's shared root (a course-of-values memo at a NON-root node, matches §11.7) with sibling
-- calls in that clause: matches §13's confirmation reads the memo through terms the lowering pass recorded,
-- which it must re-address over everything the walk binds at its base — `f` and
-- every sibling of the block (clauses/lower.rs `Walker::added_at_base`). With
-- the siblings counted in two of the three places only, clause 3 of `st` did not confirm.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

mutual
  data Tr : Type 0 where
    nd : Fo → Tr
  data Fo : Type 0 where
    fn : Fo
    fc : Tr → Fo → Fo

abbrev mutual
  st : Tr → ℕ → ℕ
  st (nd f) zero = sf f zero
  st (nd f) (suc zero) = suc (sf f zero)
  st (nd f) (suc (suc n)) = suc (st (nd f) n) + sf f n
  sf : Fo → ℕ → ℕ
  sf fn n = n
  sf (fc t f) n = st t n + sf f n
