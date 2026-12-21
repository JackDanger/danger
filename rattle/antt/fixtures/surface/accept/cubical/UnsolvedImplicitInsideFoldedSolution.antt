-- expect: accept
-- nf: three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The shape of the library's `path-id-path` (lib/src/Identity.antt), which the glued change first
-- broke: a candidate solution read back with solved implicits FOLDED hides an UNSOLVED implicit
-- inside one of them (here the implicits of `◌≡◌`/`pathJ` around `idToPath (pathToId p)`), so its
-- scope cannot be judged nor it be pruned at its real arguments — the unifier must re-read the
-- candidate through solved implicits before deciding (unify.rs, `inner_unsolved` in the
-- read-back ladder); with the folded reading two level implicits were left apart and the
-- declaration failed as "expected ◌≡◌ {?ℓ7} …, but this has type ◌≡◌ {?ℓ4} …".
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

abbrev conn {ℓ} : {A : Type ℓ} {x y : A} (p : x ≡ y) → (i j : 𝕀) → A [ i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j ]
conn {x = x} p = λ i j. hcom 0 j x [ i = 0 ↦ _. x | i = 1 ↦ k. p k ]

abbrev pathJ {ℓ ℓ'} : {A : Type ℓ} {x : A} (P : (y : A) → x ≡ y → Type ℓ')
    → P x refl → {y : A} (p : x ≡ y) → P y p
pathJ P d p = coe 0 1 (i. P (conn p i 1) (λ j. conn p i j)) d

abbrev idToPath {ℓ} : {A : Type ℓ} {a b : A} → Id {ℓ} A a b → a ≡ b
idToPath {A = A} {a = a} {b = b} q = J A a (λ b _. a ≡ b) refl b q

abbrev pathToId {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → Id {ℓ} A a b
pathToId {A = A} {a = a} p = coe 0 1 (i. Id A a (p i)) Prim.refl

abbrev pathToId-refl {ℓ} : {A : Type ℓ} {a : A} → pathToId (refl {a = a}) ≡ Prim.refl
pathToId-refl {A = A} {a = a} = λ j. coe j 1 (i. Id A a a) Prim.refl

abbrev path-id-path {ℓ} : {A : Type ℓ} {a b : A} (p : a ≡ b) → idToPath (pathToId p) ≡ p
path-id-path {a = a} p =
    pathJ (λ y p. idToPath (pathToId p) ≡ p) (λ j. idToPath (pathToId-refl {a = a} j)) p

abbrev three : ℕ
three = suc (suc (suc zero))
