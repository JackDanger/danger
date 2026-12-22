-- expect: accept
-- nf: three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `?n ≡ idn ?n` met inside a Π domain's boundary before anything fixes ?n (the third argument
-- does, later): the right-hand side is the definition `idn` FOLDED, which the occurs check used
-- to read as ?n occurring in its own solution — "TypeMismatch: expected type `Path ℕ ?0 ?0 →
-- Path ℕ ?0 (idn ?0)` …". Unfolded it is ?n itself: the same-metavariable case (unify.rs
-- flex_rigid; the library-shaped instance is
-- SameMetavariableBehindADefinition).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = Path A a b

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev three : ℕ
three = suc (suc (suc zero))

abbrev idn : ℕ → ℕ
idn n = n

abbrev idP : {k : ℕ} → ((i : 𝕀) → ℕ [ i = 0 ↦ k | i = 1 ↦ k ]) → ((i : 𝕀) → ℕ [ i = 0 ↦ k | i = 1 ↦ k ])
idP p = p

abbrev om : (n : ℕ) → (((i : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ]) → ((i : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ idn n ])) → n ≡ three → ℕ
om n f q = n

abbrev t : ℕ
t = om _ idP refl
