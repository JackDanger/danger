-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A two-dimensional constructor in a PARAMETERIZED declaration whose faces are an earlier path
-- constructor at the parameters and a field (`seg A a j`) and earlier point constructors at a
-- field: the cylinder on A with a square filling each segment's "degenerate square". In a
-- boundary an earlier path constructor is written as elsewhere — the constant applied to the
-- declaration's own parameters (docs/kernel/signatures.md R3: exactly those, in order), its
-- fields, then dimension terms over this constructor's dimensions and 0/1 (Cavallo–Harper, CHTT
-- Part IV Def. 3.1, Fig. 2). The corners agree because `seg A a 0 ≡ inl a`. The method for `sq`
-- is the extension type over its square whose faces read the constructor's dependently: the
-- `seg` face becomes `mseg a @ j`, the point faces `minl a`, `minr a` (docs/kernel/eliminators.md:
-- an earlier constructor reads as its method at the fields; docs/kernel/extension-types.md §7).

data Cyl (A : Type 0) : Type 0 where
  inl : A → Cyl A
  inr : A → Cyl A
  seg : (a : A) → (j : 𝕀) → Cyl A [j = 0 ↦ inl a | j = 1 ↦ inr a]
  sq  : (a : A) → (i j : 𝕀) → Cyl A [i = 0 ↦ seg A a j | i = 1 ↦ seg A a j | j = 0 ↦ inl a | j = 1 ↦ inr a]

ind : (A : Type 0) (P : Cyl A → Type 0)
    → (minl : (a : A) → P (inl a)) (minr : (a : A) → P (inr a))
    → (mseg : (a : A) → PathP (j. P (seg A a j)) (minl a) (minr a))
    → (msq : (a : A) → Ext (i j. P (sq A a i j)) [i = 0 ↦ mseg a @ j | i = 1 ↦ mseg a @ j | j = 0 ↦ minl a | j = 1 ↦ minr a])
    → (x : Cyl A) → P x
ind = λ A P minl minr mseg msq x. elim Cyl {0} A P minl minr mseg msq x

ind-sq : (A : Type 0) (P : Cyl A → Type 0)
    → (minl : (a : A) → P (inl a)) (minr : (a : A) → P (inr a))
    → (mseg : (a : A) → PathP (j. P (seg A a j)) (minl a) (minr a))
    → (msq : (a : A) → Ext (i j. P (sq A a i j)) [i = 0 ↦ mseg a @ j | i = 1 ↦ mseg a @ j | j = 0 ↦ minl a | j = 1 ↦ minr a])
    → (a : A) (i j : 𝕀)
    → Path (P (sq A a i j)) (ind A P minl minr mseg msq (sq A a i j)) (msq a @ i j)
ind-sq = λ A P minl minr mseg msq a (i j : 𝕀). ⟨_⟩ msq a @ i j

-- faces through the earlier path constructor, and a corner
sq-i1 : (A : Type 0) (a : A) (j : 𝕀) → Path (Cyl A) (sq A a 1 j) (seg A a j)
sq-i1 = λ A a (j : 𝕀). ⟨_⟩ seg A a j
sq-corner : (A : Type 0) (a : A) → Path (Cyl A) (sq A a 1 1) (inr a)
sq-corner = λ A a. ⟨_⟩ inr a
