-- expect: accept
-- nf: three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A flex-flex pair in disguise: `?1 A a b p ≡ ?4 x̄` where `?4` (sym's implicit) was solved to
-- `λ x̄. ?1 A a b p` with `?1` (useM's) still open. The solved side is a glued node; classified as
-- RIGID it becomes flex-rigid and "?1 occurs in its own solution" — a definite error — where
-- looking through the glued node shows the same `?1` and the
-- pair is equal by congruence (unify.rs shape/blocker look through solved metavariables' glued
-- nodes; met in lib/src/Path.antt's motives).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = Path A a b

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ _. a ]

abbrev useM {ℓ ℓ'} : {A : Type ℓ} {x : A} (P : (y : A) → x ≡ y → Type ℓ') → {y : A} (p : x ≡ y) → Type ℓ'
useM P {y = y} p = P y p

abbrev v5 {ℓ} : {A : Type ℓ} {a b : A} (p : a ≡ b) → Type ℓ
v5 p = useM (λ y p. sym p ≡ sym p) p

abbrev v6 {ℓ} : {A : Type ℓ} {a b : A} (p : a ≡ b) → Type ℓ
v6 p = useM (λ y p. sym (sym p) ≡ sym (sym p)) p

abbrev three : ℕ
three = suc (suc (suc zero))
