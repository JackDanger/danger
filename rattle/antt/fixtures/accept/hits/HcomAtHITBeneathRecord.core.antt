-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- hcom at `{s : S¹}` is admitted at the record's head and composes its field by hcom at S¹ (docs/kernel/cubical.md, record rule; docs/kernel/hits.md "This stage"). `projIs` pins that the projection at a variable dimension IS the composite at S¹, and its face equation holds on the projection: under i = 1 it is `loop 1 ≡ base`.
-- The declared-record twin, with a second field depending on the first, is fixtures/accept/hits/HcomRecordWithHITField.core.antt.

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]

R : Type 0
R = {s : S¹}

-- a composite formed at a type VARIABLE, to name "hcom at S¹" (refused written directly)
hc : (T : Type 0) (x : T) (p : Path T x x) → Path T x x
hc = λ T x p. ⟨i⟩ hcom 0 1 T [i = 0 ↦ j. x | i = 1 ↦ j. p @ j] (p @ i)

twiceR : (i : 𝕀) → R
twiceR = λ (i : 𝕀). hcom 0 1 R [i = 0 ↦ j. record {s = base} | i = 1 ↦ j. record {s = loop j}] (record {s = loop i})

projIs : (i : 𝕀) → Path S¹ (twiceR i).s (hc S¹ base (⟨j⟩ loop j) @ i)
projIs = λ (i : 𝕀). ⟨_⟩ (twiceR i).s

twice : Path S¹ base base
twice = ⟨i⟩ (twiceR i).s

-- the face equation on the projection, checked under the cofibration
face1 : (i : 𝕀) → [i = 1] → Path S¹ ((twiceR i).s) base
face1 = λ (i : 𝕀). λ [i = 1]. ⟨_⟩ base
