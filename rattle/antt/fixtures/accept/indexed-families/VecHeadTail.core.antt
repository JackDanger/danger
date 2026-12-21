-- expect: accept
-- nf: rest
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- head and tail of a non-empty vector, the two ways docs/kernel/indexed-families.md discusses.
-- (1) By a large-elimination motive that computes the result type from the index (head only
-- needs this). (2) By the general method the clause compiler will use (GMM §4.2;
-- S6 "head/tail via Id equations by hand"): generalize the motive over an equation between the
-- scrutinee's index and `suc n`, dismiss the `vnil` case with a derived no-confusion fact for ℕ
-- (zero is not a successor — by large elimination on the equation), repair the `vcons` case's
-- type by transporting along suc-injectivity, and apply the whole thing to `refl`. Because J
-- computes on refl, the clause `tail n (vcons n x xs) = xs` then holds DEFINITIONALLY for
-- variables n x xs — `tail-β` below is proved by refl — which is the property decision (d) was
-- made for. `rest` is the tail of a concrete vector, a constructor term in normal form.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Empty : Type 0 where

data Unit : Type 0 where
  tt : Unit

data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

subst : (A : Type 0) (P : A → Type 0) (x y : A) → Id A x y → P x → P y
subst = λ A P x y p px. elim Id {0} A x (λ b _. P b) px y p

cong : (A B : Type 0) (f : A → B) (x y : A) → Id A x y → Id B (f x) (f y)
cong = λ A B f x y p. elim Id {0} A x (λ b _. Id B (f x) (f b)) refl y p

absurd : (A : Type 0) → Empty → A
absurd = λ A e. elim Empty {0} (λ _. A) e

-- no confusion for ℕ, the two facts needed: zero ≠ suc n (transport tt : IsZero zero to
-- IsZero (suc n) ≡ Empty) and suc m = suc n → m = n (cong pred)
IsZero : ℕ → Type 0
IsZero = λ k. elim ℕ {1} (λ _. Type 0) Unit (λ _ _. Empty) k

zero-not-suc : (n : ℕ) → Id ℕ zero (suc n) → Empty
zero-not-suc = λ n e. subst ℕ IsZero zero (suc n) e tt

pred : ℕ → ℕ
pred = λ k. elim ℕ {0} (λ _. ℕ) zero (λ j _. j) k

suc-inj : (m n : ℕ) → Id ℕ (suc m) (suc n) → Id ℕ m n
suc-inj = λ m n e. cong ℕ ℕ pred (suc m) (suc n) e

-- (1) head by large elimination: the motive sends length zero to Unit and suc m to A
headL : (A : Type 0) (n : ℕ) → Vec A (suc n) → A
headL = λ A n v.
  elim Vec {0} A (λ k _. elim ℕ {1} (λ _. Type 0) Unit (λ _ _. A) k) tt (λ m x xs _. x) (suc n) v

-- (2) head and tail by the motive-with-equation method
head : (A : Type 0) (n : ℕ) → Vec A (suc n) → A
head = λ A n v.
  elim Vec {0} A (λ k _. Id ℕ k (suc n) → A)
    (λ e. absurd A (zero-not-suc n e))
    (λ m x xs _ e. x)
    (suc n) v refl

tail : (A : Type 0) (n : ℕ) → Vec A (suc n) → Vec A n
tail = λ A n v.
  elim Vec {0} A (λ k _. Id ℕ k (suc n) → Vec A n)
    (λ e. absurd (Vec A n) (zero-not-suc n e))
    (λ m x xs _ e. subst ℕ (λ k. Vec A k) m n (suc-inj m n e) xs)
    (suc n) v refl

-- the clauses hold by computation, for variables: each β-law is refl
headL-β : (A : Type 0) (n : ℕ) (x : A) (xs : Vec A n) → Id A (headL A n (vcons n x xs)) x
headL-β = λ A n x xs. refl

head-β : (A : Type 0) (n : ℕ) (x : A) (xs : Vec A n) → Id A (head A n (vcons n x xs)) x
head-β = λ A n x xs. refl

tail-β : (A : Type 0) (n : ℕ) (x : A) (xs : Vec A n) → Id (Vec A n) (tail A n (vcons n x xs)) xs
tail-β = λ A n x xs. refl

v3 : Vec ℕ (suc (suc (suc zero)))
v3 = vcons (suc (suc zero)) zero (vcons (suc zero) (suc zero) (vcons zero (suc (suc zero)) vnil))

rest : Vec ℕ (suc (suc zero))
rest = tail ℕ (suc (suc zero)) v3
