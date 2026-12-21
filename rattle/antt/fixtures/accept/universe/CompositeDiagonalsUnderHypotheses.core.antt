-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The diagonal laws at formal composite types, coe r r ≡ id and hcom r r ≡ cap (docs/kernel/
-- cubical.md "The Kan operations"; docs/kernel/universe.md "Notes for the evaluator": "Both coe
-- and hcom at a composite are the identity at r = r' … so without it evaluation order would be
-- observable"), when the two dimensions are distinct variables y, k identified only by a
-- HYPOTHESIS [y = k] in the context (diagHyp), or only on the face of a Sub type that the
-- generically built, let-bound value is restricted to afterward (diagSub, hdiagSub: the value exists first,
-- the equation arrives by restriction). Then: an hcom at a composite C j with a tube on the
-- composite's OWN face j = 0 — there the type is B and the tube an ordinary line in B, so under
-- [j = 0] the hcom is its tube's end (hface, hfaceAt; cubical.md: φ ⊢ hcom … ≡ t[s/z]); the cap of
-- an hcom in the composite at m = 0 is the cap of the hcom's end (capHm0, by hcom's face equation
-- and cap's congruence); coe y y of a box literal is that literal (coeBoxRR); and a box / cap
-- written at dimensions 0 1 checks against a composite type formed at r 1 under the hypothesis
-- [r = 0] (boxHyp, capHyp) — the type's dimensions are compared in the cofibration theory, not
-- syntactically (universe.md: box and cap are checkable where the type "still is a formal
-- composite at those dimensions").

C : (A B : Type 0) (P : Path (Type 0) A B) → 𝕀 → Type 0
C = λ A B P (j : 𝕀). hcom 0 1 (Type 0) [j = 0 ↦ z. P @ z] A
Cs : (A B : Type 0) (P : Path (Type 0) A B) → 𝕀 → 𝕀 → Type 0
Cs = λ A B P (j x : 𝕀). hcom 0 x (Type 0) [j = 0 ↦ z. P @ z] A
bc : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) → B → C A B P j
bc = λ A B P (j : 𝕀) b. box 0 1 A [j = 0 ↦ (z. P @ z) b] (coe 1 0 (z. P @ z) b)

-- coe y k under the hypothesis y = k is the identity (the line is a composite line)
diagHyp : (A B : Type 0) (P : Path (Type 0) A B) (j y k : 𝕀) (t : Cs A B P j y) → [y = k] → Path (Cs A B P j k) (coe y k (x. Cs A B P j x) t) t
diagHyp = λ A B P (j y k : 𝕀) t. λ [y = k]. ⟨_⟩ t
-- built generically in (y, k), then restricted: the same through a Sub type
diagSub : (A B : Type 0) (P : Path (Type 0) A B) (j y k : 𝕀) (t : Cs A B P j y) → Sub (Cs A B P j k) [y = k ↦ t]
diagSub = λ A B P (j y k : 𝕀) t. let v : Cs A B P j k = coe y k (x. Cs A B P j x) t in in_s v
-- hcom y k at a composite, likewise
hdiagSub : (A B : Type 0) (P : Path (Type 0) A B) (j y k m : 𝕀) (u : 𝕀 → C A B P j) → Sub (C A B P j) [y = k ∨ m = 0 ↦ [y = k ↦ u y | m = 0 ↦ u k]]
hdiagSub = λ A B P (j y k m : 𝕀) u. let v : C A B P j = hcom y k (C A B P j) [m = 0 ↦ w. u w] (u y) in in_s v
-- a tube on the composite's own face j = 0 (there the type is B and the tube an ordinary line in B)
hface : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (u : 𝕀 → [j = 0] → B) (t : Sub (C A B P j) [j = 0 ↦ u 0 *]) → C A B P j
hface = λ A B P (j : 𝕀) u t. hcom 0 1 (C A B P j) [j = 0 ↦ y. u y *] (out_s t)
hfaceAt : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (u : 𝕀 → [j = 0] → B) (t : Sub (C A B P j) [j = 0 ↦ u 0 *]) → [j = 0] → Path B (hface A B P j u t) (u 1 *)
hfaceAt = λ A B P (j : 𝕀) u t. λ [j = 0]. ⟨_⟩ u 1 *
-- cap of an hcom in the composite is the hcom of the caps with the extra tubes the rule adds; here
-- only its agreement with cap at the hcom's end m = 0 is stated
capH : (A B : Type 0) (P : Path (Type 0) A B) (j m : 𝕀) (u : 𝕀 → C A B P j) → A
capH = λ A B P (j m : 𝕀) u. cap 0 1 A [j = 0 ↦ z. P @ z] (hcom 0 1 (C A B P j) [m = 0 ↦ w. u w] (u 0))
capHm0 : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (u : 𝕀 → C A B P j) → Path A (capH A B P j 0 u) (cap 0 1 A [j = 0 ↦ z. P @ z] (u 1))
capHm0 = λ A B P (j : 𝕀) u. ⟨_⟩ capH A B P j 0 u
-- coe of a box then cap vs the direct formula is not required definitionally; but coe r r of a box literal is the literal
coeBoxRR : (A B : Type 0) (P : Path (Type 0) A B) (j y : 𝕀) (b : B) → Path (C A B P j) (coe y y (x. C A B P j) (bc A B P j b)) (bc A B P j b)
coeBoxRR = λ A B P (j y : 𝕀) b. ⟨_⟩ bc A B P j b
-- composite at dimensions given by variables equal under a hypothesis: box r s vs type at r' s'
boxHyp : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (r : 𝕀) (b : B) → [r = 0] → hcom r 1 (Type 0) [j = 0 ↦ z. P @ z] (P @ r)
boxHyp = λ A B P (j r : 𝕀) b. λ [r = 0]. box 0 1 A [j = 0 ↦ (z. P @ z) b] (coe 1 0 (z. P @ z) b)
capHyp : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (r : 𝕀) (t : hcom r 1 (Type 0) [j = 0 ↦ z. P @ z] (P @ r)) → [r = 0] → A
capHyp = λ A B P (j r : 𝕀) t. λ [r = 0]. cap 0 1 A [j = 0 ↦ z. P @ z] t
