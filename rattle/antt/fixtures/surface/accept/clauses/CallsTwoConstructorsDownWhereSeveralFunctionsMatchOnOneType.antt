-- expect: accept
-- nf: answers
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Several functions of a `mutual` block on one plain data type, with a call that is no hypothesis of the first match (
-- matches §11.7, "Patterns two constructors deep"). The one elimination then binds the type's course-of-values
-- memo for all the functions, over the tuple of their motives, and every call on a part of the matched argument is a component of the
-- memo: on a variable that the pattern binds two or three constructors down, and on a field as the pattern has taken it apart, the
-- function's own call or a sibling's.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data List (A : Type 0) : Type 0 where
  nil  : List A
  cons : A → List A → List A

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ _. x

-- the function's own call two down; its sibling has no nested pattern, and binds the memo all the same
abbrev mutual
  even : ℕ → Bool
  even zero          = true
  even (suc zero)    = false
  even (suc (suc n)) = even n
  odd : ℕ → Bool
  odd zero    = false
  odd (suc n) = even n

even-step : (n : ℕ) → even (suc (suc n)) ≡ even n
even-step n = refl

-- a sibling's call on a field that the pattern took apart, and one two down
abbrev mutual
  up : ℕ → ℕ
  up zero          = zero
  up (suc zero)    = suc zero
  up (suc (suc n)) = suc (down (suc n))
  down : ℕ → ℕ
  down zero          = zero
  down (suc zero)    = zero
  down (suc (suc n)) = suc (up n)

-- three functions, three constructors down
abbrev mutual
  t0 : ℕ → ℕ
  t0 zero                = zero
  t0 (suc zero)          = zero
  t0 (suc (suc zero))    = zero
  t0 (suc (suc (suc n))) = suc (t1 n)
  t1 : ℕ → ℕ
  t1 zero    = zero
  t1 (suc n) = t2 n
  t2 : ℕ → ℕ
  t2 zero          = zero
  t2 (suc zero)    = zero
  t2 (suc (suc n)) = t0 (suc n)

-- a parameter left out, further arguments, a `where` block
abbrev mutual
  pairs : {A : Type 0} → List A → List A → List A
  pairs nil                  acc = acc
  pairs (cons x nil)         acc = cons x acc
  pairs (cons x (cons y ys)) acc = rest none ys (cons y (cons x acc))
    where
      none : ℕ
      none = zero
  rest : {A : Type 0} → ℕ → List A → List A → List A
  rest k nil         acc = acc
  rest k (cons x xs) acc = pairs xs (cons x acc)

-- the parameter written, at a field that the pattern took apart
abbrev mutual
  ca : (A : Type 0) → List A → ℕ → ℕ
  ca A nil                  k = k
  ca A (cons x nil)         k = suc k
  ca A (cons x (cons y ys)) k = cb (suc k) A (cons y ys)
  cb : ℕ → (A : Type 0) → List A → ℕ
  cb k A nil         = k
  cb k A (cons x xs) = ca A xs (suc k)

-- the parameter is a value, and a later pattern takes the function's own argument for it apart
data P (n : ℕ) : Type 0 where
  pz : P n
  ps : P n → P n

abbrev mutual
  pa : (n : ℕ) → P n → ℕ
  pa n       pz          = n
  pa zero    (ps pz)     = zero
  pa (suc m) (ps pz)     = m
  pa zero    (ps (ps x)) = pb zero (ps x)
  pa (suc m) (ps (ps x)) = pb (suc m) (ps x)
  pb : (n : ℕ) → P n → ℕ
  pb n pz     = n
  pb n (ps x) = pa n x

-- an indexed family
abbrev mutual
  va : {A : Type 0} {n : ℕ} → Vec A n → ℕ
  va vnil                     = zero
  va (vcons x vnil)           = suc zero
  va (vcons x (vcons y ys))   = suc (vb ys)
  vb : {A : Type 0} {n : ℕ} → Vec A n → ℕ
  vb vnil         = zero
  vb (vcons x xs) = va xs

-- an abstract block, and a lemma at a variable
mutual
  a0 : ℕ → ℕ
  a0 zero          = zero
  a0 (suc zero)    = zero
  a0 (suc (suc n)) = suc (a1 n)
  a1 : ℕ → ℕ
  a1 zero    = zero
  a1 (suc n) = a0 n

a-step : (n : ℕ) → a0 (suc (suc (suc n))) ≡ suc (a0 n)
unfolding a0
a-step n = refl

abbrev three : ℕ
three = suc (suc (suc zero))
abbrev four : ℕ
four = suc three

abbrev answers : Bool × Bool × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ
answers =
  ( even four
  , odd four
  , up four
  , down four
  , t0 (suc (suc four))
  , pairs (cons zero (cons (suc zero) (cons four nil))) nil
  , ca ℕ (cons zero (cons zero (cons zero nil))) zero
  , va (vcons zero (vcons zero (vcons zero vnil)))
  , pa three (ps (ps (ps pz)))
  )
