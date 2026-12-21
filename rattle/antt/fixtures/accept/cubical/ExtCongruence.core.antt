-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Type equality at extension types is EXTENSIONAL (docs/kernel/extension-types.md §3): two
-- spellings of one boundary — faces reordered, a face given twice, a disjunctive face versus its
-- two halves, an equation written the other way round — are one type, and every operation that
-- inspects the type (coe, hcom, application, the checker) must respect that: equal types coerce
-- to equal values and a term of one type is a term of the other. §4 item 8 is the instance of this
-- that the first implementation got wrong; these pin the principle for the other spellings.

T1 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → 𝕀 → Type 0
T1 = λ A a b (z : 𝕀). Ext (i. A z) [i = 0 ↦ a z | i = 1 ↦ b z]

-- reordered, and 1 = i for i = 1
T2 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → 𝕀 → Type 0
T2 = λ A a b (z : 𝕀). Ext (i. A z) [1 = i ↦ b z | i = 0 ↦ a z]

-- a face given twice
T3 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → 𝕀 → Type 0
T3 = λ A a b (z : 𝕀). Ext (i. A z) [i = 0 ↦ a z | i = 1 ↦ b z | i = 0 ↦ a z]

-- one disjunctive face whose component is a split
T4 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → 𝕀 → Type 0
T4 = λ A a b (z : 𝕀). Ext (i. A z) [i = 0 ∨ i = 1 ↦ [i = 0 ↦ a z | i = 1 ↦ b z]]

-- The spellings are compared in the extension type with no faces, Ext (z. Type 0) [].
same12 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → Path (Ext (z. Type 0) []) (⟨z⟩ T1 A a b z) (⟨z⟩ T2 A a b z)
same12 = λ A a b. ⟨_⟩ ⟨z⟩ T1 A a b z
same13 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → Path (Ext (z. Type 0) []) (⟨z⟩ T1 A a b z) (⟨z⟩ T3 A a b z)
same13 = λ A a b. ⟨_⟩ ⟨z⟩ T1 A a b z
same14 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → Path (Ext (z. Type 0) []) (⟨z⟩ T1 A a b z) (⟨z⟩ T4 A a b z)
same14 = λ A a b. ⟨_⟩ ⟨z⟩ T1 A a b z

-- a term of one is a term of the others
across : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) → T1 A a b 0 → T4 A a b 0
across = λ A a b e. e

-- equal types coerce alike (congruence of ≡ under coe) …
coe12 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) (e : T1 A a b 0)
      → Path (T1 A a b 1) (coe 0 1 (z. T1 A a b z) e) (coe 0 1 (z. T2 A a b z) e)
coe12 = λ A a b e. ⟨_⟩ coe 0 1 (z. T1 A a b z) e
coe13 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) (e : T1 A a b 0)
      → Path (T1 A a b 1) (coe 0 1 (z. T1 A a b z) e) (coe 0 1 (z. T3 A a b z) e)
coe13 = λ A a b e. ⟨_⟩ coe 0 1 (z. T1 A a b z) e
coe14 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) (e : T1 A a b 0)
      → Path (T1 A a b 1) (coe 0 1 (z. T1 A a b z) e) (coe 0 1 (z. T4 A a b z) e)
coe14 = λ A a b e. ⟨_⟩ coe 0 1 (z. T1 A a b z) e

-- … and compose alike
hcom14 : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) (k : 𝕀) (t : 𝕀 → T1 A a b 0)
       → Path (T1 A a b 0) (hcom 0 1 (T1 A a b 0) [k = 0 ↦ w. t w] (t 0)) (hcom 0 1 (T4 A a b 0) [k = 0 ↦ w. t w] (t 0))
hcom14 = λ A a b (k : 𝕀) t. ⟨_⟩ hcom 0 1 (T1 A a b 0) [k = 0 ↦ w. t w] (t 0)

-- a type LINE that is one spelling at an open dimension and another at its end (through the
-- ends of an applied path's type) coerces coherently: evaluate-then-restrict agrees
L : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) (w : 𝕀) → 𝕀 → Type 0
L = λ A a b (w : 𝕀) (y : 𝕀). ((same14 A a b) @ w) @ y

open : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) (w : 𝕀) (e : T1 A a b 0) (j : 𝕀) → A 1
open = λ A a b (w : 𝕀) e (j : 𝕀). (coe 0 1 (z. L A a b w z) e) @ j

atOne : (A : 𝕀 → Type 0) (a : (z : 𝕀) → A z) (b : (z : 𝕀) → A z) (e : T1 A a b 0) (j : 𝕀)
      → Path (A 1) (open A a b 1 e j) (open A a b 0 e j)
atOne = λ A a b e (j : 𝕀). ⟨_⟩ open A a b 0 e j
