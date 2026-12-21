-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (The motive is written, `as (λ c _. Unit)`: the nested `mk` wants the context's `b` to be
-- `true`, and nothing in scope at an `elim` expression is solved: matches §12.2. Clauses cannot serve here: `u`, at a pretype, stays,
-- and its type names `b` (§15.2). Where the words below tell how such a match is compiled, they tell of an earlier compiler.)
-- An `elim` on a named variable is no split of the function: it refines nothing of the context, so nothing in the context stands
-- in its way (docs/elaborator/s4 §4.10 (ii), matches §12). The nested pattern `mk` wants `b` to be `true`; the motive ranges
-- over `b`, and `u`, whose pretype mentions `b`, stays as it is.
-- The same match made by the function, as a bare `elim [ … ]`, is refused as `IndexEquationNotSolved` (crates/antt-elab/src/tests/lower.rs, `en3`).
data Bool : Type 0 where
  true false : Bool

data Unit : Type 0 where
  tt : Unit

data W : Bool → Type 0 where
  mk : W true

data D : Bool → Type 0 where
  d : (c : Bool) → W c → D c

abbrev en2 : (i : 𝕀) (b : Bool) (u : Bool [ i = 0 ↦ b ]) (x : D b) → Unit
en2 i b u x = elim x as (λ c _. Unit) [ d c mk ↦ tt ]
