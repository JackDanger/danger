-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- coe and hcom at an extension type of TWO dimensions, written out (docs/kernel/cubical.md, "The Kan operations", the lines Ext;
-- docs/kernel/theory.md, rows HE.1a and HE.2). The family and the boundary tell the two dimensions apart, so a rule that put the
-- first for both, or the two in the other order, would give another term.
-- fixtures/accept/theory/HE1aCoeAtAnExtensionType.core.antt and HE2HcomAtAnExtensionType.core.antt have one dimension.

coe-row : (A : 𝕀 → 𝕀 → 𝕀 → Type 0) (u : (z j : 𝕀) → A z 0 j) (r s : 𝕀) (e : Ext (i j. A r i j) [i = 0 ↦ u r j]) →
  Path (Ext (i j. A s i j) [i = 0 ↦ u s j])
    (coe r s (z. Ext (i j. A z i j) [i = 0 ↦ u z j]) e)
    (⟨i j⟩ hcom r s (A s i j) [i = 0 ↦ z. coe z s (w. A w i j) (u z j)]
      (coe r s (w. A w i j) (e @ i j)))
coe-row = λ A u (r s : 𝕀) e. ⟨_⟩ coe r s (z. Ext (i j. A z i j) [i = 0 ↦ u z j]) e

hcom-row : (A : 𝕀 → 𝕀 → Type 0) (u : (j : 𝕀) → A 0 j) (r s : 𝕀) (ψ : 𝔽)
  (t : (z : 𝕀) → [z = r ∨ ψ] → Ext (i j. A i j) [i = 0 ↦ u j]) →
  Path (Ext (i j. A i j) [i = 0 ↦ u j])
    (hcom r s (Ext (i j. A i j) [i = 0 ↦ u j]) [ψ ↦ z. t z *] (t r *))
    (⟨i j⟩ hcom r s (A i j) [i = 0 ↦ _. u j | ψ ↦ z. t z * @ i j]
      (t r * @ i j))
hcom-row = λ A u (r s : 𝕀) (ψ : 𝔽) t. ⟨_⟩ hcom r s (Ext (i j. A i j) [i = 0 ↦ u j]) [ψ ↦ z. t z *] (t r *)
