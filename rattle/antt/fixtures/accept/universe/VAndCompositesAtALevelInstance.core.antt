-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A definition used at level arguments is its body with those levels put for its parameters
-- (docs/kernel/theory.md, row Δ1). Asked of V, vin and vproj, at each end and at a variable, of box and cap
-- on the diagonal, and of a box under its face.

vAtOne {u} : Type (u + 1)
vAtOne = V 1 [] (Type u) []

atVAtOne : Path (Type 6) (vAtOne {5}) (Type 5)
atVAtOne = ⟨_⟩ Type 5

vAtZero {u} : Equiv {u + 1} (Type u) (Type u) → Type (u + 1)
vAtZero = λ e. V 0 (Type u) (Type u) e

atVAtZero : (e : Equiv {6} (Type 5) (Type 5)) → Path (Type 6) (vAtZero {5} e) (Type 5)
atVAtZero = λ e. ⟨_⟩ Type 5

vinAtOne {u} : (T : Type (u + 1) → Type 0) (a : (A : Type (u + 1)) → T A) → T (Type u)
vinAtOne = λ T a. vin 1 [] (T (Type u)) [] [] (a (Type u))

atVinAtOne : (T : Type 6 → Type 0) (a : (A : Type 6) → T A) → Path (T (Type 5)) (vinAtOne {5} T a) (a (Type 5))
atVinAtOne = λ T a. ⟨_⟩ a (Type 5)

vinAtZero {u} : (T : Type (u + 1) → Type 0) (e : (A : Type (u + 1)) → Equiv {0} (T A) (T A))
  (a : (A : Type (u + 1)) → T A) → T (Type u)
vinAtZero = λ T e a. vin 0 (T (Type u)) (T (Type u)) (e (Type u)) (a (Type u)) ((e (Type u)).0 (a (Type u)))

atVinAtZero : (T : Type 6 → Type 0) (e : (A : Type 6) → Equiv {0} (T A) (T A)) (a : (A : Type 6) → T A) →
  Path (T (Type 5)) (vinAtZero {5} T e a) (a (Type 5))
atVinAtZero = λ T e a. ⟨_⟩ a (Type 5)

vprojAtOne {u} : (T : Type (u + 1) → Type 0) (a : (A : Type (u + 1)) → T A) → T (Type u)
vprojAtOne = λ T a. vproj 1 [] (T (Type u)) [] (a (Type u))

atVprojAtOne : (T : Type 6 → Type 0) (a : (A : Type 6) → T A) → Path (T (Type 5)) (vprojAtOne {5} T a) (a (Type 5))
atVprojAtOne = λ T a. ⟨_⟩ a (Type 5)

vprojAtZero {u} : (T : Type (u + 1) → Type 0) (e : (A : Type (u + 1)) → Equiv {0} (T A) (T A))
  (a : (A : Type (u + 1)) → T A) → T (Type u)
vprojAtZero = λ T e a. vproj 0 (T (Type u)) (T (Type u)) (e (Type u)) (a (Type u))

atVprojAtZero : (T : Type 6 → Type 0) (e : (A : Type 6) → Equiv {0} (T A) (T A)) (a : (A : Type 6) → T A) →
  Path (T (Type 5)) (vprojAtZero {5} T e a) ((e (Type 5)).0 (a (Type 5)))
atVprojAtZero = λ T e a. ⟨_⟩ (e (Type 5)).0 (a (Type 5))

boxOnTheDiagonal {u} : (j : 𝕀) (T : Type (u + 1) → Type 0) (a : (A : Type (u + 1)) → T A) → T (Type u)
boxOnTheDiagonal = λ (j : 𝕀) T a. box 0 0 (T (Type u)) [j = 0 ↦ (z. T (Type u)) (a (Type u))] (a (Type u))

atBox : (j : 𝕀) (T : Type 6 → Type 0) (a : (A : Type 6) → T A) → Path (T (Type 5)) (boxOnTheDiagonal {5} j T a) (a (Type 5))
atBox = λ (j : 𝕀) T a. ⟨_⟩ a (Type 5)

boxUnderItsFace {u} : (T : Type (u + 1) → Type 0) (a : (A : Type (u + 1)) → T A) → T (Type u)
boxUnderItsFace = λ T a. box 0 1 (T (Type u)) [⊤ ↦ (z. T (Type u)) (a (Type u))] (coe 1 0 (z. T (Type u)) (a (Type u)))

atBoxUnderItsFace : (T : Type 6 → Type 0) (a : (A : Type 6) → T A) → Path (T (Type 5)) (boxUnderItsFace {5} T a) (a (Type 5))
atBoxUnderItsFace = λ T a. ⟨_⟩ a (Type 5)

capOnTheDiagonal {u} : (j : 𝕀) (T : Type (u + 1) → Type 0) (a : (A : Type (u + 1)) → T A) → T (Type u)
capOnTheDiagonal = λ (j : 𝕀) T a. cap 0 0 (T (Type u)) [j = 0 ↦ z. T (Type u)] (a (Type u))

atCap : (j : 𝕀) (T : Type 6 → Type 0) (a : (A : Type 6) → T A) → Path (T (Type 5)) (capOnTheDiagonal {5} j T a) (a (Type 5))
atCap = λ (j : 𝕀) T a. ⟨_⟩ a (Type 5)

viaV {u} : (i : 𝕀) (T : Type (u + 1) → Type 0) (e : (A : Type (u + 1)) → Equiv {0} (T A) (T A)) → Type 0
viaV = λ (i : 𝕀) T e. V i (T (Type u)) (T (Type u)) (e (Type u))

atV : (i : 𝕀) (T : Type 6 → Type 0) (e : (A : Type 6) → Equiv {0} (T A) (T A)) →
  Path (Type 0) (viaV {5} i T e) (V i (T (Type 5)) (T (Type 5)) (e (Type 5)))
atV = λ (i : 𝕀) T e. ⟨_⟩ V i (T (Type 5)) (T (Type 5)) (e (Type 5))

viaVin {u} : (i : 𝕀) (T : Type (u + 1) → Type 0) (e : (A : Type (u + 1)) → Equiv {0} (T A) (T A))
  (a : (A : Type (u + 1)) → T A) → V i (T (Type u)) (T (Type u)) (e (Type u))
viaVin = λ (i : 𝕀) T e a. vin i (T (Type u)) (T (Type u)) (e (Type u)) (a (Type u)) ((e (Type u)).0 (a (Type u)))

atVin : (i : 𝕀) (T : Type 6 → Type 0) (e : (A : Type 6) → Equiv {0} (T A) (T A)) (a : (A : Type 6) → T A) →
  Path (V i (T (Type 5)) (T (Type 5)) (e (Type 5))) (viaVin {5} i T e a)
    (vin i (T (Type 5)) (T (Type 5)) (e (Type 5)) (a (Type 5)) ((e (Type 5)).0 (a (Type 5))))
atVin = λ (i : 𝕀) T e a. ⟨_⟩ vin i (T (Type 5)) (T (Type 5)) (e (Type 5)) (a (Type 5)) ((e (Type 5)).0 (a (Type 5)))

viaVproj {u} : (i : 𝕀) (T : Type (u + 1) → Type 0) (e : (A : Type (u + 1)) → Equiv {0} (T A) (T A))
  (t : V i (T (Type u)) (T (Type u)) (e (Type u))) → T (Type u)
viaVproj = λ (i : 𝕀) T e t. vproj i (T (Type u)) (T (Type u)) (e (Type u)) t

-- the value is made first (bound by a let), where i is a variable, and read under i's faces afterward
vprojLands : (i : 𝕀) (T : Type 6 → Type 0) (e : (A : Type 6) → Equiv {0} (T A) (T A))
  (t : V i (T (Type 5)) (T (Type 5)) (e (Type 5))) →
  Sub (T (Type 5)) [i = 0 ∨ i = 1 ↦ [i = 0 ↦ (e (Type 5)).0 t | i = 1 ↦ t]]
vprojLands = λ (i : 𝕀) T e t. let y : T (Type 5) = viaVproj {5} i T e t in in_s y
