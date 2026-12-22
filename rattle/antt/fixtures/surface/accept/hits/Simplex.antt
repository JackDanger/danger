-- expect: accept
-- nf: interior
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A face on the DIAGONAL, in the surface language: the 2-simplex as a higher inductive type —
-- three points, three edges, and a triangle whose faces are j = 0 ↦ e01 i, i = 1 ↦ e12 j and the
-- diagonal i = j ↦ e02 i (docs/kernel/extension-types.md §7; Cavallo–Harper Def. 3.1 admits r = r'
-- between dimension variables; that no dimension has both its endpoint faces — the boundary is
-- not "valid" in their sense — is admitted (docs/kernel/extension-types.md §10 (d))). The three corner
-- agreements are ordinary conversions the kernel checks on the signature: at i = 1 ∧ j = 0,
-- e01 1 ≡ v1 ≡ e12 0; at j = 0 ∧ i = j, e01 0 ≡ v0 ≡ e02 0; at i = 1 ∧ i = j, e12 1 ≡ v2 ≡ e02 1.
-- No nested path type states this boundary; the surface twin of accept/hits/Simplex.core.antt.
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data Δ² : Type 0 where
  v0 v1 v2 : Δ²
  e01 : (i : 𝕀) → Δ² [ i = 0 ↦ v0 | i = 1 ↦ v1 ]
  e12 : (j : 𝕀) → Δ² [ j = 0 ↦ v1 | j = 1 ↦ v2 ]
  e02 : (k : 𝕀) → Δ² [ k = 0 ↦ v0 | k = 1 ↦ v2 ]
  tri : (i j : 𝕀) → Δ² [ j = 0 ↦ e01 i | i = 1 ↦ e12 j | i = j ↦ e02 i ]

-- the faces by computation, the diagonal among them, and a corner
abbrev onDiag : (k : 𝕀) → Path {0} Δ² (tri k k) (e02 k)
onDiag k = λ _. e02 k

abbrev onBase : (i : 𝕀) → Path {0} Δ² (tri i 0) (e01 i)
onBase i = λ _. e01 i

abbrev atTop : Path {0} Δ² (tri 1 1) v2
atTop = λ _. v2

-- above the diagonal nothing is prescribed: tri 0 1 is a value, not a point constructor
abbrev interior : Δ²
interior = tri 0 1

-- the triangle as an element of its extension type, and that type's diagonal on a variable
abbrev TriT : Type 0
TriT = (i j : 𝕀) → Δ² [ j = 0 ↦ e01 i | i = 1 ↦ e12 j | i = j ↦ e02 i ]

abbrev triE : TriT
triE = λ i j. tri i j

abbrev varDiag : (t : TriT) (k : 𝕀) → Path {0} Δ² (t k k) (e02 k)
varDiag t k = λ _. e02 k
