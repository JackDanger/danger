-- expect: accept
-- nf: readAtTheEnd
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A vin carries the parts of its type, vin r A B e u v (docs/kernel/theory.md, row P6), and a dimension
-- substitution acts on them as on every other part of a value (docs/soundness-ledger.md, stability under
-- substitution). In the tube every part but r and B mentions k. Under j = 0 the composite is its tube at k := 1
-- (row H5), so the normal form is G 1 of the vin with A 1 and E 1. The type directs the comparison of two elements
-- of a V type, so only the normal form shows whether the carried A and e were moved.

readAtTheEnd : (A : 𝕀 → Type 0) (B C : Type 0) (E : (k : 𝕀) → Equiv {0} (A k) B) (a : (k : 𝕀) → A k) (r : 𝕀)
  (G : (k : 𝕀) → V r (A k) B (E k) → C) (j : 𝕀) → [j = 0] → C
readAtTheEnd = λ A B C E a (r : 𝕀) G (j : 𝕀).
  let h : C = hcom 0 1 C [j = 0 ↦ k. G k (vin r (A k) B (E k) (a k) ((E k).0 (a k)))]
    (G 0 (vin r (A 0) B (E 0) (a 0) ((E 0).0 (a 0))))
  in λ [j = 0]. h
