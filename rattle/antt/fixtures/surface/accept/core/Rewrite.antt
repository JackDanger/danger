-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The `rw` / `rw⁻¹` elaboration forms (docs/surface-syntax.md §2.5, docs/elaborator/s4 §4.13):
-- `rw e t` with `e : a ≡ b` abstracts every position of the goal AS IT COMPUTES that
-- is judgmentally `a`, checks `t` against the motive at `b`, and is the kernel's
-- `coe 1 0 (i. M (e i)) t` — so each declaration below is admitted only if the kernel re-checks
-- that coercion at the stated type. One declaration per clause of the rule's search that a plain
-- program shows; the cubical clauses (a face that restricts `a`, a path application's carried
-- boundary, the incoherent square, a redundant system component) are unit tests
-- in crates/antt-elab/src/tests/rw.rs, which can inspect the motive found:
--   +-comm      the occurrence `k + n` exists only once the goal has computed (under `suc`, after `◌+◌`
--               has taken a step): the design note's §1 example; `two+one` applies it at closed constructor terms, where the
--               kernel checks the produced coercion's type against the stated one by computation
--   +-suc'      `rw⁻¹` abstracts the right endpoint: `subst` with the motive found
--   viaDelta    an occurrence hidden behind a definition (`double n` is `n + n`)
--   prefix      a spine prefix `g n` of `g n m` is a position, at type `ℕ → ℕ`
--   etaSigma    η: `p.0` is a position of `R p` because the normal form is `R (p.0 , p.1)`
--   underPi     positions under a binder of the goal
--   remedy      a hypothesis whose TYPE mentions the rewritten term goes into the goal through a
--               typed `let` (nothing in the context is generalized for the user)
--   nested      several paths: nesting, each `rw` searching its own goal
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ _. a ]

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev subst {ℓ ℓ'} : {A : Type ℓ} (P : A → Type ℓ') {x y : A} → x ≡ y → P x → P y
subst P p u = coe 0 1 (i. P (p i)) u

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
+-suc zero k = refl
+-suc (suc n) k = ap suc (+-suc n k)

abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc k) n = rw (+-comm k n) (sym (+-suc n k))

abbrev two+one : suc (suc zero) + suc zero ≡ suc zero + suc (suc zero)
two+one = +-comm (suc (suc zero)) (suc zero)

abbrev +-suc' : (n k : ℕ) → suc (n + k) ≡ n + suc k
+-suc' n k = rw⁻¹ (+-suc n k) refl

abbrev double : ℕ → ℕ
double n = n + n

abbrev viaDelta : (n k : ℕ) → n + n ≡ k → double n ≡ k
viaDelta n k e = rw e refl

abbrev prefix : (g : ℕ → ℕ → ℕ) (h : ℕ → ℕ) (n m : ℕ) → g n ≡ h → h m ≡ zero → g n m ≡ zero
prefix g h n m e q = rw e q

abbrev etaSigma : (R : ℕ × ℕ → Type 0) (p : ℕ × ℕ) (m : ℕ) → p.0 ≡ m → R (m , p.1) → R p
etaSigma R p m e r = rw e r

abbrev underPi : (f : ℕ → ℕ → ℕ) (n k m : ℕ) → k + n ≡ m → ((y : ℕ) → f m y ≡ y) → (y : ℕ) → f (k + n) y ≡ y
underPi f n k m e h = rw e h

abbrev remedy : (T : ℕ → Type 0) (Q : (m : ℕ) → T m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : T (n + zero))
    → ((w : T n) → Q n w) → Q (n + zero) v
remedy T Q n e v q = let r : (w : T (n + zero)) → Q (n + zero) w = rw e q in r v

abbrev nested : (f : ℕ → ℕ → ℕ) (a b c d : ℕ) → a ≡ c → b ≡ d → f c d ≡ zero → f a b ≡ zero
nested f a b c d p q h = rw p (rw q h)
