-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An interval argument that a cubical subtype's boundary names is PINNED at a split together with
-- the subtype (matches §15.2): neither is re-bound by the motive, so a recursive call
-- keeps both as they are — the dimension read as a dimension and compared with the one the
-- hypothesis keeps (matches §11.8, `structural_call`'s kept arguments; guards against the kept dimension
-- being checked as a term and refused, "`i` is an interval or cofibration variable used as a
-- term"), whether the pair is bound before the matched argument (`g`) or after it (`h`).
-- `reject/clauses/KeptDimensionVaried` writes another dimension there.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev g : (i : 𝕀) (m : ℕ [ i = 0 ↦ zero ]) → ℕ → ℕ
g i m zero = m
g i m (suc n) = suc (g i m n)

abbrev h : ℕ → (i : 𝕀) (m : ℕ [ i = 0 ↦ zero ]) → ℕ
h zero i m = m
h (suc n) i m = suc (h n i m)

abbrev «use» : ℕ
«use» = g 1 (suc zero) (h (suc zero) 1 zero)
