-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Three dimensions: `cell` is a cube all of whose six faces are the point — the 3-sphere as a
-- cube with its boundary collapsed. The method is ONE element of the extension type over the
-- cube whose six faces are the point's method (docs/kernel/extension-types.md §7), stated by
-- hand in `ind`; ι at variables i, j, k is one application at the three dimensions. The twelve
-- pairwise corner agreements are all pt ≡ pt.

data S³ : Type 0 where
  pt   : S³
  cell : (i j k : 𝕀) → S³ [i = 0 ↦ pt | i = 1 ↦ pt | j = 0 ↦ pt | j = 1 ↦ pt | k = 0 ↦ pt | k = 1 ↦ pt]

ind : (P : S³ → Type 0) (m : P pt)
    → (mc : Ext (i j k. P (cell i j k)) [i = 0 ↦ m | i = 1 ↦ m | j = 0 ↦ m | j = 1 ↦ m | k = 0 ↦ m | k = 1 ↦ m])
    → (x : S³) → P x
ind = λ P m mc x. elim S³ {0} P m mc x

ind-cell : (P : S³ → Type 0) (m : P pt)
    → (mc : Ext (i j k. P (cell i j k)) [i = 0 ↦ m | i = 1 ↦ m | j = 0 ↦ m | j = 1 ↦ m | k = 0 ↦ m | k = 1 ↦ m])
    → (i j k : 𝕀)
    → Path (P (cell i j k)) (ind P m mc (cell i j k)) (mc @ i j k)
ind-cell = λ P m mc (i j k : 𝕀). ⟨_⟩ mc @ i j k

-- the same cube as an element of the triply NESTED path type (a different type; both exist)
nested : (P : S³ → Type 0) (m : P pt)
    → Ext (i j k. P (cell i j k)) [i = 0 ↦ m | i = 1 ↦ m | j = 0 ↦ m | j = 1 ↦ m | k = 0 ↦ m | k = 1 ↦ m]
    → PathP (i. PathP (j. PathP (k. P (cell i j k)) m m) (⟨k⟩ m) (⟨k⟩ m)) (⟨j⟩ ⟨k⟩ m) (⟨j⟩ ⟨k⟩ m)
nested = λ P m mc. ⟨i⟩ ⟨j⟩ ⟨k⟩ mc @ i j k

-- an edge and a face of the cube are the point
edge : (k : 𝕀) → Path S³ (cell 0 1 k) pt
edge = λ (k : 𝕀). ⟨_⟩ pt
face : (j k : 𝕀) → Path S³ (cell 1 j k) pt
face = λ (j k : 𝕀). ⟨_⟩ pt
