-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A parameter of the type on which a `mutual` block recurses is a term over the functions' arguments (matches §11.9.3, 3 (c)).
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Eq {A : Type 0} (x : A) : A → Type 0 where
  rf : Eq x x

data Wrap (A : Type 0) : Type 0 where
  wrap : A → Wrap A

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

mutual
  data Tree (A : Type 0) : Type 0 where
    node : A → Forest A → Tree A
  data Forest (A : Type 0) : Type 0 where
    fnil  : Forest A
    fcons : Tree A → Forest A → Forest A

data L (A : Type 0) : Type 0 where
  lnil : L A
  lcons : A → L A → L A

abbrev mutual
  size_t : (A : Type 0) → Tree (Wrap A) → ℕ
  size_t A (node a f) = suc (size_f A f)
  size_f : (A : Type 0) → Forest (Wrap A) → ℕ
  size_f A fnil = zero
  size_f A (fcons t f) = size_t A t

sizes : Eq (size_t ℕ (node (wrap zero) (fcons (node (wrap zero) fnil) fnil))) (suc (suc zero))
sizes = rf

-- Two arguments in two orders, beside one that varies, and a call two constructors down.
abbrev mutual
  even : (A B : Type 0) → L (A × B) → ℕ
  even A B lnil = zero
  even A B (lcons a l) = odd B (suc zero) A l
  odd : (B : Type 0) (w : ℕ) (A : Type 0) → L (A × B) → ℕ
  odd B w A lnil = w
  odd B w A (lcons a lnil) = zero
  odd B w A (lcons a (lcons b l)) = suc (even A B l)

evens : Eq (even ℕ ℕ (lcons (zero , zero) lnil)) (suc zero)
evens = rf

-- A family that is applied, and a dependent pair.
abbrev mutual
  up : (F : Type 0 → Type 0) (A : Type 0) (B : A → Type 0) → L (F A × ((x : A) × B x)) → ℕ
  up F A B lnil = zero
  up F A B (lcons a l) = down A B F l
  down : (A : Type 0) (B : A → Type 0) (F : Type 0 → Type 0) → L (F A × ((x : A) × B x)) → ℕ
  down A B F lnil = zero
  down A B F (lcons a l) = suc (up F A B l)

-- A shared argument is matched on.
abbrev mutual
  width : (n : ℕ) → L (Vec ℕ n) → ℕ
  width zero lnil = zero
  width (suc n) lnil = n
  width n (lcons x l) = skip n l
  skip : (n : ℕ) → L (Vec ℕ n) → ℕ
  skip n lnil = zero
  skip n (lcons x l) = width n l

widths : Eq (width (suc zero) (lcons (cons zero nil) (lcons (cons zero nil) lnil))) zero
widths = rf
