-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Recursion two constructors down on a COMPONENT of a tuple pattern. A component stands at a place of its own and is recursed on as any variable,
-- through `ℕ.Below` (matches §8.1; §11.1, the places `.k`; §11.4).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev tp : ℕ × ℕ → ℕ
tp (zero , k) = k
tp (suc zero , k) = k
tp (suc (suc n) , k) = tp (n , suc k)
