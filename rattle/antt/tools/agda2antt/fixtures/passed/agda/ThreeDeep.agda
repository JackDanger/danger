-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module ThreeDeep where
open import Pre

h1 : T → ℕ → L
h1 (lf v) a = cons v (cons a nil)
h1 (node l r) a = g1 (suc a) a
  where
  g1 : ℕ → ℕ → L
  g1 x y = app (h1 l x) (g2 y x)
    where
    g2 : ℕ → ℕ → L
    g2 u w = app (h1 r (plus u y)) (g3 w u)
      where
      g3 : ℕ → ℕ → L
      g3 s zero = h1 l (plus s x)
      g3 s (suc t) = app (h1 r t) (h1 l (plus w s))

h1-a : h1 tC n2 ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons zero (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))
h1-a = refl
h1-b : h1 tB zero ≡ (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons zero (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons zero (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) nil))))))))))))))))))
h1-b = refl

-- as h1, and the parent matches on its second argument, so nothing is general
h2 : T → ℕ → ℕ → L
h2 (lf v) zero b = cons v (cons b nil)
h2 (lf v) (suc a) b = cons v (cons a (cons b nil))
h2 (node l r) a b = g1 (suc b) b
  where
  g1 : ℕ → ℕ → L
  g1 x y = app (h2 l a x) (g2 y x)
    where
    g2 : ℕ → ℕ → L
    g2 u w = app (h2 r a (plus u y)) (g3 w u)
      where
      g3 : ℕ → ℕ → L
      g3 s zero = h2 l a (plus s x)
      g3 s (suc t) = app (h2 r a t) (h2 l a (plus w s))

h2-a : h2 tC n2 n1 ≡ (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons zero (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons zero (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc zero))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc zero)))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
h2-a = refl

-- nested calls
k1 : T → ℕ → ℕ
k1 (lf v) a = plus v (plus a a)
k1 (node l r) a = go (suc a)
  where
  go : ℕ → ℕ
  go zero = k1 l (k1 r a)
  go (suc x) = k1 l (k1 r (k1 l x))

k1-a : k1 tB n1 ≡ (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
k1-a = refl

k2 : T → ℕ → ℕ → ℕ
k2 (lf v) a b = plus v (plus a (plus b b))
k2 (node l r) a b = go b a
  where
  go : ℕ → ℕ → ℕ
  go x y = k2 l (k2 r x y) (k2 r y (k2 l y x))

k2-a : k2 tA n1 n2 ≡ (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))))))))))))))
k2-a = refl
