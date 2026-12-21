-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- What stands as a pattern in the type of an implicit that is met whole is determined too, and each use infers it (s4 §4.11).
infix 4 ◌≡◌
abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A x y = (i : 𝕀) → A i [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A} x y = PathP (λ _. A) x y

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Q : ℕ → Type 0 where
  mk : (n : ℕ) → Q n

flip :
    {A : Type 0} {a b c d : A} {p : a ≡ c} {q : b ≡ d} {r : a ≡ b} {s : c ≡ d}
    → PathP (λ i. p i ≡ q i) r s
    → PathP (λ j. r j ≡ s j) p q
flip x = λ j i. x i j

flip_flip :
    {A : Type 0} {a b c d : A} {p : a ≡ c} {q : b ≡ d} {r : a ≡ b} {s : c ≡ d}
    → PathP (λ i. p i ≡ q i) r s
    → PathP (λ i. p i ≡ q i) r s
flip_flip x = flip (flip x)

cube :
    {A : Type 0} {a b : A} {p q : a ≡ b} {r s : p ≡ q} {t : r ≡ s} (P : A → Type 0)
    → ((i j k : 𝕀) → P (t i j k))
    → ℕ
cube _ _ = zero

a_flat_cube : (f : 𝕀 → ℕ) → ((i : 𝕀) → Q (f i)) → ℕ
a_flat_cube f e = cube Q (λ i j k. e k)

by_the_result : {a b : ℕ} {p : a ≡ b} → (i : 𝕀) → Q (p i) [ ]
by_the_result {p} = λ i. mk (p i)

checked : (f : 𝕀 → ℕ) → (i : 𝕀) → Q (f i) [ ]
checked f = by_the_result

field_by_field : {e : ℕ × ℕ} {p : e.0 ≡ e.1} → ((i : 𝕀) → Q (p i)) → ℕ
field_by_field _ = zero

a_pair : (f : 𝕀 → ℕ) → ((i : 𝕀) → Q (f i)) → ℕ
a_pair f e = field_by_field e

data Line : Type 0 where
  line : {a b : ℕ} {p : a ≡ b} → ((i : 𝕀) → Q (p i) [ ]) → Line

a_constructor : (f : 𝕀 → ℕ) → ((i : 𝕀) → Q (f i) [ ]) → Line
a_constructor f e = line e

record Tag (n : ℕ) : Type 0 where
  x : ℕ

tagged : (n : ℕ) {t : Tag n} → Q t.x → ℕ
tagged _ _ = zero

record Ord (A : Type 0) : Type 1 where
  le : A → A → Type 0

ordered : (A : Type 0) ⦃o : Ord A⦄ {a b : A} → o.le a b → ℕ
ordered _ _ = zero

beside_an_instance : ⦃o : Ord ℕ⦄ {a b : ℕ} {p : a ≡ b} → ((i : 𝕀) → Q (p i)) → ℕ
beside_an_instance _ = zero

looked_up : ⦃o : Ord ℕ⦄ (f : 𝕀 → ℕ) → ((i : 𝕀) → Q (f i)) → ℕ
looked_up f e = beside_an_instance e
