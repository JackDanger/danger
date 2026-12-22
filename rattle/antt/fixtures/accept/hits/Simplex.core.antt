-- expect: accept
-- nf: degenerate
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A face on the DIAGONAL: the 2-simplex as a higher inductive type — three points, three edges,
-- and a triangle `Δ i j` whose faces are i = 0 ↦ e₀ j, j = 1 ↦ e₁ i and the diagonal i = j ↦ e₂ i
-- (docs/kernel/extension-types.md §7; Cavallo–Harper Def. 3.1 admits r = r' between dimension
-- variables). The three corner agreements are checked as ordinary terms: at i = 0 ∧ j = 1,
-- e₀ 1 ≡ b ≡ e₁ 0; at i = 0 ∧ i = j, e₀ 0 ≡ a ≡ e₂ 0; at j = 1 ∧ i = j, e₁ 1 ≡ c ≡ e₂ 1. The
-- method for Δ is ONE element of the extension type over the square whose boundary is those
-- three faces read dependently — a type no nested PathP can state (the diagonal) and one whose
-- boundary is not "valid" in Cavallo–Harper's sense either (no dimension has both endpoints),
-- admitted because composition here takes any tube shape (docs/kernel/extension-types.md §10, letter (d)).

data Δ² : Type 0 where
  a  : Δ²
  b  : Δ²
  c  : Δ²
  e0 : (j : 𝕀) → Δ² [j = 0 ↦ a | j = 1 ↦ b]
  e1 : (i : 𝕀) → Δ² [i = 0 ↦ b | i = 1 ↦ c]
  e2 : (i : 𝕀) → Δ² [i = 0 ↦ a | i = 1 ↦ c]
  Δ  : (i j : 𝕀) → Δ² [i = 0 ↦ e0 j | j = 1 ↦ e1 i | i = j ↦ e2 i]

-- the faces by computation, the diagonal among them, and a corner
onDiag : (k : 𝕀) → Path Δ² (Δ k k) (e2 k)
onDiag = λ (k : 𝕀). ⟨_⟩ e2 k
onLeft : (j : 𝕀) → Path Δ² (Δ 0 j) (e0 j)
onLeft = λ (j : 𝕀). ⟨_⟩ e0 j
atTop : Path Δ² (Δ 1 1) c
atTop = ⟨_⟩ c
-- below the diagonal nothing is prescribed: Δ 1 0 is a value, not a point constructor
interior : Δ²
interior = Δ 1 0

-- the triangle as an element of its extension type
tri : Ext (i j. Δ²) [i = 0 ↦ e0 j | j = 1 ↦ e1 i | i = j ↦ e2 i]
tri = ⟨i j⟩ Δ i j

-- the induction principle, the triangle's method type stated by hand
M : (P : Δ² → Type 0) (ma : P a) (mb : P b) (mc : P c)
  → PathP (j. P (e0 j)) ma mb → PathP (i. P (e1 i)) mb mc → PathP (i. P (e2 i)) ma mc → Type 0
M = λ P ma mb mc m0 m1 m2. Ext (i j. P (Δ i j)) [i = 0 ↦ m0 @ j | j = 1 ↦ m1 @ i | i = j ↦ m2 @ i]

ind : (P : Δ² → Type 0) (ma : P a) (mb : P b) (mc : P c)
    → (m0 : PathP (j. P (e0 j)) ma mb) (m1 : PathP (i. P (e1 i)) mb mc) (m2 : PathP (i. P (e2 i)) ma mc)
    → (mt : M P ma mb mc m0 m1 m2) (x : Δ²) → P x
ind = λ P ma mb mc m0 m1 m2 mt x. elim Δ² {0} P ma mb mc m0 m1 m2 mt x

-- ι at variables: the method applied at both dimensions
ind-Δ : (P : Δ² → Type 0) (ma : P a) (mb : P b) (mc : P c)
    → (m0 : PathP (j. P (e0 j)) ma mb) (m1 : PathP (i. P (e1 i)) mb mc) (m2 : PathP (i. P (e2 i)) ma mc)
    → (mt : M P ma mb mc m0 m1 m2) (i j : 𝕀)
    → Path (P (Δ i j)) (ind P ma mb mc m0 m1 m2 mt (Δ i j)) (mt @ i j)
ind-Δ = λ P ma mb mc m0 m1 m2 mt (i j : 𝕀). ⟨_⟩ mt @ i j

-- on the diagonal the elimination is the diagonal edge's method — by the term route (Δ k k ≡ e2 k)
-- and by the value route (built at variables i, j, restricted to i = j afterward)
ind-diag : (P : Δ² → Type 0) (ma : P a) (mb : P b) (mc : P c)
    → (m0 : PathP (j. P (e0 j)) ma mb) (m1 : PathP (i. P (e1 i)) mb mc) (m2 : PathP (i. P (e2 i)) ma mc)
    → (mt : M P ma mb mc m0 m1 m2) (k : 𝕀)
    → Path (P (e2 k)) (ind P ma mb mc m0 m1 m2 mt (Δ k k)) (m2 @ k)
ind-diag = λ P ma mb mc m0 m1 m2 mt (k : 𝕀). ⟨_⟩ m2 @ k
carried : (P : Δ² → Type 0) (ma : P a) (mb : P b) (mc : P c)
    → (m0 : PathP (j. P (e0 j)) ma mb) (m1 : PathP (i. P (e1 i)) mb mc) (m2 : PathP (i. P (e2 i)) ma mc)
    → (mt : M P ma mb mc m0 m1 m2) (i j : 𝕀) (y : P (Δ i j))
    → Path (P (Δ i j)) (elim Δ² {0} P ma mb mc m0 m1 m2 mt (Δ i j)) y
    → [i = j] → Path (P (e2 i)) (m2 @ i) y
carried = λ P ma mb mc m0 m1 m2 mt (i j : 𝕀) y α. λ [i = j]. α

-- a recursive use: the degeneracy Δ² → Δ² collapsing the triangle onto the edge e2 (every point
-- to its image on that edge: b ↦ c), whose triangle method is e2 at the LATER dimension j — its
-- faces: i = 0 ↦ e2 j (e0's image), j = 1 ↦ c, i = j ↦ e2 i
degen : Δ² → Δ²
degen = λ x. elim Δ² {0} (λ _. Δ²) a c c (⟨j⟩ e2 j) (⟨i⟩ c) (⟨i⟩ e2 i) (⟨i j⟩ e2 j) x

degenerate : Ext (i j. Δ²) [i = 0 ↦ e2 j | j = 1 ↦ c | i = j ↦ e2 i]
degenerate = ⟨i j⟩ degen (Δ i j)
