-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The scrutinee's type fixes a field of the constructor, through an index, to the context's `p`, and a TUPLE pattern stands at that field: `(x , y)`
-- reads `p`'s components, and refines nothing (matches §7.5; §4.7, the row for a tuple pattern at a solved field). A constructor pattern there stays
-- refused: reject/clauses/ElimMatchesAnImplicitFieldThatTheIndexFixes. Guards against a refusal as
-- `NotYetSupported`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data WP : ℕ × ℕ → ℕ → Type 0 where
  wp : (q : ℕ × ℕ) → (n : ℕ) → WP q (suc n)

abbrev h : (p : ℕ × ℕ) → (m : ℕ) → WP p (suc m) → ℕ
h p m w = elim w [ wp (x , y) n ↦ x ]
