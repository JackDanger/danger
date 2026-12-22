-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module InALemma where
open import Pre

g1 : T → ℕ → L
g1 (lf v) a = cons v (cons a nil)
g1 (node l r) a = go (suc a)
  where
  go : ℕ → L
  go x = app (g1 l x) (g1 r a)

g1-a : g1 tC n1 ≡ (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) nil))))))))))
g1-a = refl

lem2 : (t : T) (a : ℕ) → g1 t a ≡ g1 t a
lem2 (lf v) a = refl
lem2 (node l r) a with even? a
... | true = refl
... | false = refl

cong′ : (f : L → L) {x y : L} → x ≡ y → f x ≡ f y
cong′ f refl = refl

lem3 : (t : T) (a : ℕ) → app (g1 t a) nil ≡ app (g1 t a) nil
lem3 (lf v) a = refl
lem3 (node l r) a with g1 l (suc a)
... | nil = refl
... | cons x xs = refl
