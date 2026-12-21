-- expect: accept
-- nf: transported
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- coe at a CLOSED sort — no parameters, every index telescope empty — is the identity, higher
-- constructors or not (docs/kernel/kan-data.md "Coercion", proposal 4: "keyed on the sort having
-- neither parameters nor indices"; Cavallo–Harper, CHTT Part IV §7.2 propose exactly this for
-- the circle and the torus; Angiuli's App. B takes it for S¹). So transport along a constant
-- line of circles moves nothing — `coe 0 1 (_. S¹) (loop i) ≡ loop i`, pinned by refl and as the
-- normal form of `transported` — and the same at the torus and at a composite value. Without this
-- rule CH Fig. 8 would give the backward composite `fhcom 1 0 (loop i; i=0 ↦ _.base, i=1 ↦
-- _.base)` instead: the same class, a different normal form. coe at a PARAMETERIZED higher sort
-- (Fig. 8's correction) is the next change and still refused.

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]

data T² : Type 0 where
  pt   : T²
  p    : (i : 𝕀) → T² [i = 0 ↦ pt | i = 1 ↦ pt]
  q    : (j : 𝕀) → T² [j = 0 ↦ pt | j = 1 ↦ pt]
  surf : (i j : 𝕀) → T² [i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i]

transported : Path S¹ base base
transported = ⟨i⟩ coe 0 1 (_. S¹) (loop i)

atLoop : (i : 𝕀) (r s : 𝕀) → Path S¹ (coe r s (_. S¹) (loop i)) (loop i)
atLoop = λ (i r s : 𝕀). ⟨_⟩ loop i

atSurf : (i j : 𝕀) → Path T² (coe 0 1 (_. T²) (surf i j)) (surf i j)
atSurf = λ (i j : 𝕀). ⟨_⟩ surf i j

atComposite : (i : 𝕀) → Path S¹ (coe 1 0 (_. S¹) (hcom 0 1 S¹ [i = 0 ↦ j. base | i = 1 ↦ j. loop j] (loop i)))
                                    (hcom 0 1 S¹ [i = 0 ↦ j. base | i = 1 ↦ j. loop j] (loop i))
atComposite = λ (i : 𝕀). ⟨_⟩ hcom 0 1 S¹ [i = 0 ↦ j. base | i = 1 ↦ j. loop j] (loop i)

-- transport in a FAMILY over the circle still does real work in the family (com's coe is at the
-- motive, not at S¹): subst along the loop in the constant family is the identity by this rule
substLoop : (x : S¹) → S¹
substLoop = λ x. coe 0 1 (i. S¹) x
