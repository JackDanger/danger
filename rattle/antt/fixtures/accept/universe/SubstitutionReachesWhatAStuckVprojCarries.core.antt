-- expect: accept
-- nf: readAtTheEnd
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- As SubstitutionReachesWhatAVinCarries, for the elimination: vproj r A B e t carries the parts of its principal's
-- type (docs/kernel/theory.md, row P6), and a dimension substitution acts on them as on every other part of a value
-- (docs/soundness-ledger.md, stability under substitution). The principal is a variable applied at k, and every
-- part but r mentions k. Under j = 0 the composite is its tube at k := 1 (row H5), so the normal form is G 1 of the
-- vproj with A 1, B 1 and E 1. SubstitutionReachesAStuckVprojsEquivalence shows by an equation that the equivalence
-- is moved. Only the normal form shows it of the two types.

readAtTheEnd : (A B : 𝕀 → Type 0) (C : Type 0) (E : (k : 𝕀) → Equiv {0} (A k) (B k)) (r : 𝕀)
  (t : (k : 𝕀) → V r (A k) (B k) (E k)) (G : (k : 𝕀) → B k → C) (j : 𝕀) → [j = 0] → C
readAtTheEnd = λ A B C E (r : 𝕀) t G (j : 𝕀).
  let h : C = hcom 0 1 C [j = 0 ↦ k. G k (vproj r (A k) (B k) (E k) (t k))] (G 0 (vproj r (A 0) (B 0) (E 0) (t 0)))
  in λ [j = 0]. h
