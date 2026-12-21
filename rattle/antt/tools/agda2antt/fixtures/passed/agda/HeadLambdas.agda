-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HeadLambdas where
open import Pre

-- clauses of different lengths; λs at the head of a body; more arguments at the mention than patterns
g1 : T → ℕ → ℕ → L
g1 (lf v) zero b = cons v (cons b nil)
g1 (lf v) (suc a) b = cons v (cons a (cons b nil))
g1 (node l r) a b = app (go zero b n1) (go n2 n3 b)
  where
  go : ℕ → ℕ → ℕ → L
  go zero = λ x y → app (g1 l a (plus x (plus y y))) (g1 r a y)
  go (suc k) x = λ y → app (g1 r a (plus y (plus x x))) (g1 l a (plus k (plus y y)))

g1-a : g1 tB n2 n4 ≡ (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))))))) nil))))))))))))))))))))))))))))))
g1-a = refl

-- a λ with a call is handed to a variable
g2 : T → ℕ → ℕ → L
g2 (lf v) zero b = cons v (cons b nil)
g2 (lf v) (suc a) b = cons v (cons a (cons b nil))
g2 (node l r) a b = go n1 (λ f → app (f b n5) (f n4 a))
  where
  go : ℕ → ((ℕ → ℕ → L) → L) → L
  go zero h = nil
  go (suc z) h = h (λ x y → app (g2 l a (plus x (plus y y))) (g2 r a (plus z x)))

g2-a : g2 tB n2 n3 ≡ (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))))))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) nil))))))))))))))))))))))))))))))
g2-a = refl

-- a λ's variable whose type depends on an own variable
mapV : (n : ℕ) → (Tag n → L) → Tag n → L
mapV n f t = app (f t) (f (tag n (cons n nil)))

g3 : T → (n : ℕ) → Tag n → L
g3 (lf v) n t = cons v (cons n (untag t))
g3 (node l r) n t = go n1 (suc n) n
  where
  go : ℕ → ℕ → ℕ → L
  go zero x y = nil
  go (suc _) x y = app (mapV x (λ s → g3 l x s) (tag x nil)) (mapV y (λ s → g3 r y s) (tag y (cons x nil)))

g3-a : g3 tB n2 (tag n2 nil) ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc zero)) nil))))))))))))))))))))))))))))
g3-a = refl

-- the helper is mentioned inside a pattern-matching λ of the parent's clause
g4 : T → ℕ → ℕ → L
g4 (lf v) a b = cons v (cons a (cons b nil))
g4 (node l r) a b = mapL (λ { zero → go a b ; (suc k) → go k a }) (cons zero (cons n3 nil))
  where
  go : ℕ → ℕ → L
  go x zero = g4 l x b
  go x (suc y) = app (g4 r y x) (g4 l x y)

g4-a : g4 tB n2 n4 ≡ (cons (suc (suc (suc zero))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons zero (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons zero (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) nil))))))))))))))))))))))))))))))
g4-a = refl

-- a match that refines a call in a type
g5 : T → ℕ
g5 (lf v) = v
g5 (node l r) = go (g5 l) refl
  where
  go : (m : ℕ) → g5 l ≡ m → ℕ
  go m refl = plus m (plus (g5 r) (g5 r))

g5-a : g5 tC ≡ (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))))))))))))))))))))))
g5-a = refl

-- a helper's type mentions another helper that calls the parent
g6 : T → ℕ → ℕ
g6 (lf v) a = plus v (plus a a)
g6 (node l r) a = use (mk a n1)
  where
  val : ℕ → ℕ → ℕ
  val zero y = g6 l y
  val (suc x) y = plus (g6 r x) (g6 l y)
  mk : (x y : ℕ) → Tag (val x y)
  mk x y = tag (val x y) (cons x (cons y nil))
  use : {m : ℕ} → Tag m → ℕ
  use {m} _ = m

g6-a : g6 tB n2 ≡ (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
g6-a = refl
