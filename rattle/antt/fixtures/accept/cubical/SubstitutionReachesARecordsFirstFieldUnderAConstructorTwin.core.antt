-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Under j = 0 the composite is its tube at k := 1 (docs/kernel/theory.md, row H5), so the first field is f 1.
-- Twin of reject/cubical/SubstitutionReachesARecordsFirstFieldUnderAConstructor.core.antt.

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  mk : {fst : ℕ; snd : ℕ} → B

claim : (C : Type 0) (f : 𝕀 → ℕ) (h : B → C) (Q : C → Type 0) (j : 𝕀)
  → Q (hcom 0 1 C [j = 0 ↦ k. h (mk (record {fst = f k; snd = zero}))] (h (mk (record {fst = f 0; snd = zero}))))
  → (m : 𝕀) → [j = 0] → Q (h (mk (record {fst = f 1; snd = zero})))
claim = λ C f h Q (j : 𝕀) y (m : 𝕀). λ [j = 0]. y
