-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A definition used at level arguments is its body with those levels put for its parameters
-- (docs/kernel/theory.md, row Δ1). Asked of a coercion's line and argument, and of a composition's type,
-- tubes and cap.

data PUnit {u} : Type u where
  ptt : PUnit

coeArg {u} : Type (u + 1)
coeArg = coe 0 1 (z. Type (u + 1)) (Type u)

atCoeArg : Path (Type 6) (coeArg {5}) (Type 5)
atCoeArg = ⟨_⟩ Type 5

viaCoe {u} : (T : Type (u + 1) → 𝕀 → Type 0) (x : (A : Type (u + 1)) → T A 0) → T (Type u) 1
viaCoe = λ T x. coe 0 1 (j. T (Type u) j) (x (Type u))

atCoe : (T : Type 6 → 𝕀 → Type 0) (x : (A : Type 6) → T A 0) →
  Path (T (Type 5) 1) (viaCoe {5} T x) (coe 0 1 (j. T (Type 5) j) (x (Type 5)))
atCoe = λ T x. ⟨_⟩ coe 0 1 (j. T (Type 5) j) (x (Type 5))

viaHcom {u} : (φ : 𝔽) (T : Type (u + 1) → Type 0) (x : (A : Type (u + 1)) → T A) → T (Type u)
viaHcom = λ (φ : 𝔽) T x. hcom 0 1 (T (Type u)) [φ ↦ j. x (Type u)] (x (Type u))

atHcom : (φ : 𝔽) (T : Type 6 → Type 0) (x : (A : Type 6) → T A) →
  Path (T (Type 5)) (viaHcom {5} φ T x) (hcom 0 1 (T (Type 5)) [φ ↦ j. x (Type 5)] (x (Type 5)))
atHcom = λ (φ : 𝔽) T x. ⟨_⟩ hcom 0 1 (T (Type 5)) [φ ↦ j. x (Type 5)] (x (Type 5))

atHcomsTrueFace : (T : Type 6 → Type 0) (x : (A : Type 6) → T A) → Path (T (Type 5)) (viaHcom {5} ⊤ T x) (x (Type 5))
atHcomsTrueFace = λ T x. ⟨_⟩ x (Type 5)

viaComposite {u} : (φ : 𝔽) → Type u
viaComposite = λ (φ : 𝔽). hcom 0 1 (Type u) [φ ↦ j. PUnit {u}] (PUnit {u})

atComposite : (φ : 𝔽) → Path (Type 5) (viaComposite {5} φ) (hcom 0 1 (Type 5) [φ ↦ j. PUnit {5}] (PUnit {5}))
atComposite = λ (φ : 𝔽). ⟨_⟩ hcom 0 1 (Type 5) [φ ↦ j. PUnit {5}] (PUnit {5})
