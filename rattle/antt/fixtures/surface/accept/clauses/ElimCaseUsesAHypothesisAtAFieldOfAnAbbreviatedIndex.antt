-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An `elim` expression refines nothing of the context. Here nothing of it needs refining: the index equation `(b , c) ≗ x` goes by components, and
-- the case's own FIELD `b` is solved as `x.0`, so `h : Holds x.0` fits (matches §12.3; §7.2, §7.5). There is one road whatever the index's
-- spelling, `W x` or `W (same-pair x)`, so the two spellings cannot get two verdicts.
-- By clauses: WhetherAnIndexIsAVariableIsAskedUpToConversionTwin's
-- `leans-by-clauses`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Holds : ℕ → Type 0 where
  holds : (n : ℕ) → Holds n

needs : (n : ℕ) → Holds n → ℕ
needs n q = n

data W : ℕ × ℕ → Type 0 where
  w : (b c : ℕ) → W (b, c)

abbrev same-pair : ℕ × ℕ → ℕ × ℕ
same-pair p = p

leans : (x : ℕ × ℕ) (h : Holds x.0) → W (same-pair x) → ℕ
leans x h v = elim v [ w b c ↦ needs b h ]
