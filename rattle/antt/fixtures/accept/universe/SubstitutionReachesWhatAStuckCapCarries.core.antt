-- expect: accept
-- nf: readAtTheEnd
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- As SubstitutionReachesWhatABoxCarries, for the elimination: a cap carries the parts of its principal's type, the
-- cap's type among them (docs/kernel/theory.md, row P7), and a dimension substitution acts on them as on every
-- other part of a value (docs/soundness-ledger.md, stability under substitution). The principal is a variable
-- applied at k, and the cap's type T k 0 and the tube z. T k z mention k. Under j = 0 the composite is its tube at
-- k := 1 (row H5), so the normal form is G 1 of the cap with T 1 throughout. SubstitutionReachesAStuckCapsTubes
-- shows by an equation that the tubes are moved. Only the normal form shows it of the cap's type.

readAtTheEnd : (C : Type 0) (T : 𝕀 → 𝕀 → Type 0) (i : 𝕀)
  (t : (k : 𝕀) → hcom 0 1 (Type 0) [i = 0 ↦ z. T k z] (T k 0)) (G : (k : 𝕀) → T k 0 → C) (j : 𝕀) → [j = 0] → C
readAtTheEnd = λ C T (i : 𝕀) t G (j : 𝕀).
  let h : C = hcom 0 1 C [j = 0 ↦ k. G k (cap 0 1 (T k 0) [i = 0 ↦ z. T k z] (t k))]
    (G 0 (cap 0 1 (T 0 0) [i = 0 ↦ z. T 0 z] (t 0)))
  in λ [j = 0]. h
