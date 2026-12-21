-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module OneType where
open import Pre

f1 : T → ℕ → ℕ → L
f1 (lf v) a b = cons v (cons a (cons b nil))
f1 (node l r) a b = go b a n1 n2
  where
  go : ℕ → ℕ → ℕ → ℕ → L
  go x y zero w = app (f1 l y x) (f1 r w a)
  go x y (suc z) w = app (f1 r x (plus y z)) (app (f1 l w b) (f1 l z w))

f1-a : f1 tA n3 n5 ≡ (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons zero (cons (suc (suc zero)) nil)))))))))
f1-a = refl
f1-b : f1 tC n3 n5 ≡ (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons zero (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc zero) (cons zero (cons (suc (suc zero)) nil)))))))))))))))))))))))))))))))))))))))
f1-b = refl

-- the second argument is matched on by the parent
f2 : T → ℕ → ℕ → L
f2 (lf v) zero b = cons v (cons b nil)
f2 (lf v) (suc a) b = cons a (cons v (cons b nil))
f2 (node l r) a b = go b a n1
  where
  go : ℕ → ℕ → ℕ → L
  go x y zero = app (f2 l a x) (f2 r a y)
  go x y (suc z) = app (f2 r a z) (app (f2 l a x) (f2 l a y))

f2-a : f2 tC n3 n5 ≡ (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons zero (cons (suc (suc zero)) (cons (suc (suc zero)) (cons zero (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) nil)))))))))))))))))))))))))))))))))))))))
f2-a = refl

-- the helper's telescope order differs from its argument order (dependent)
f3 : T → ℕ → ℕ → L
f3 (lf v) a b = cons v (cons a (cons b nil))
f3 (node l r) a b = go (tag b nil) (tag a nil) 
  where
  go : {i j : ℕ} → Tag i → Tag j → L
  go {i} {j} (tag _ xs) (tag _ ys) = app (f3 l j i) (f3 r i b)

f3-a : f3 tC n3 n5 ≡ (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) nil)))))))))))))))
f3-a = refl

-- own variables passed in several orders to one and the same field
f4 : T → ℕ → ℕ → ℕ → L
f4 (lf v) a b c = cons v (cons a (cons b (cons c nil)))
f4 (node l r) a b c = go c a b
  where
  go : ℕ → ℕ → ℕ → L
  go x y z = app (f4 l x y z) (app (f4 l z x y) (app (f4 l y z x) (f4 r z y x)))

f4-a : f4 tB n1 n3 n5 ≡ (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) nil))))))))))))))))))))))))))))))))))))))))))))))))))))
f4-a = refl
