-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module Pre where
open import Base public

data L : Set where
  nil : L
  cons : ℕ → L → L

app : L → L → L
app nil ys = ys
app (cons x xs) ys = cons x (app xs ys)

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

data T : Set where
  lf : ℕ → T
  node : T → T → T

data Maybe′ : Set where
  none : Maybe′
  some : ℕ → Maybe′

pred? : ℕ → Maybe′
pred? zero = none
pred? (suc n) = some n

even? : ℕ → Bool
even? zero = true
even? (suc zero) = false
even? (suc (suc n)) = even? n

data Tri : Set where
  one : ℕ → Tri
  two : ℕ → ℕ → Tri
  three : ℕ → ℕ → ℕ → Tri

mkTri : ℕ → ℕ → Tri
mkTri zero b = one (suc b)
mkTri (suc zero) b = two b (suc (suc b))
mkTri (suc (suc a)) b = three a (suc b) (suc (suc (suc (plus a b))))

mapL : (ℕ → L) → L → L
mapL f nil = nil
mapL f (cons x xs) = app (f x) (mapL f xs)

data Tag : ℕ → Set where
  tag : (n : ℕ) → L → Tag n

untag : {n : ℕ} → Tag n → L
untag (tag _ xs) = xs

n1 n2 n3 n4 n5 : ℕ
n1 = suc zero
n2 = suc n1
n3 = suc n2
n4 = suc n3
n5 = suc n4

tA tB tC : T
tA = node (lf n1) (lf n2)
tB = node (node (lf n1) (lf n2)) (lf n3)
tC = node (node (lf n1) (node (lf n4) (lf n5))) (node (lf n2) (lf n3))
