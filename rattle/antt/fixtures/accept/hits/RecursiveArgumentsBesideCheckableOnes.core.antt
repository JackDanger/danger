-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Earlier path constructors are given checkable arguments and recursive ones together, three constructors
-- deep: infinitary fields applied in two steps, λ faces, inner arguments made of outer ones
-- (docs/kernel/hits.md, "External arguments are bound"). `idT` gives each constructor for its own method, at
-- a constant motive, so it checks only if every dependent reading is the face itself.
-- (The derivation binds no argument of an earlier path constructor: its method takes each as it is given.)
data T (A : Type 0) (a : A) : Type 0 where
  leaf : A → T A a
  nd   : T A a → T A a
  sup  : (A → T A a) → T A a
  l1   : (h : A → A) → (u : T A a) → (g : A → T A a) → (k : A → A) → (x : 𝕀) → T A a
       [ x = 0 ↦ nd (g (h (k a))) | x = 1 ↦ nd u ]
  l2   : (h : A → A) → (g : (A → A) → A → T A a) → (b : A) → (x y : 𝕀) → T A a
       [ y = 0 ↦ l1 A a [⊤ ↦ λ c. h c] (g [⊤ ↦ λ c. h b] (h b)) (g [⊤ ↦ h]) [⊤ ↦ λ c. b] x
       | y = 1 ↦ l1 A a [⊤ ↦ λ c. h c] (l1 A a [⊤ ↦ λ c. b] (g h b) (λ e. g [⊤ ↦ λ c. e] (h e)) [⊤ ↦ h] x) (λ e. l1 A a [⊤ ↦ λ c. e] (g h e) (g [⊤ ↦ λ c. h e]) h x) [⊤ ↦ λ c. b] x ]
  l3   : (x y z : 𝕀) → T A a
       [ z = 0 ↦ l2 A a [⊤ ↦ λ c. c] (λ φ e. nd (leaf (φ e))) [⊤ ↦ a] x y
       | z = 1 ↦ l2 A a [⊤ ↦ λ c. a] (λ φ e. l1 A a φ (leaf e) (λ c. leaf (φ c)) [⊤ ↦ λ c. φ e] y) a x y ]

idT : (A : Type 0) (a : A) → T A a → T A a
idT = λ A a t. elim T {0} A a (λ _. T A a) (λ e. leaf e) (λ u hu. nd hu) (λ g hg. sup hg)
   (λ h u hu g hg k. ⟨x⟩ l1 A a h hu hg k x)
   (λ h g hg b. ⟨x y⟩ l2 A a h hg b x y)
   (⟨x y z⟩ l3 A a x y z) t

n1 : (A : Type 0) (a : A) (x y z : 𝕀) → T A a
n1 = λ A a (x y z : 𝕀). idT A a (l3 A a x y z)
n2 : (A : Type 0) (a : A) (x y : 𝕀) → T A a
n2 = λ A a (x y : 𝕀). idT A a (l3 A a x y 1)
n3 : (A : Type 0) (a : A) (x : 𝕀) → T A a
n3 = λ A a (x : 𝕀). idT A a (l3 A a x 1 1)
n4 : (A : Type 0) (a : A) → T A a
n4 = λ A a. idT A a (l3 A a 0 1 1)
n5 : (A : Type 0) (a : A) (h : A → A) (g : (A → A) → A → T A a) (x : 𝕀) → T A a
n5 = λ A a h g (x : 𝕀). idT A a (l2 A a h g a x 1)
n6 : (A : Type 0) (a : A) (h : A → A) (g : (A → A) → A → T A a) → T A a
n6 = λ A a h g. idT A a (l2 A a h g a 0 1)

