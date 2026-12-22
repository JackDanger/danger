-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module NamesACall where
open import Pre

-- helpers that only name a call, with arguments in another order, used twice, under a λ, and in each other
b1 : T → ℕ → ℕ → L
b1 (lf v) a b = cons v (cons a (cons b nil))
b1 (node l r) a b = app (ih b a) (app (ih a n1) (mapL (λ a → ih2 a b) (cons n4 (cons n5 nil))))
  where
  ih : ℕ → ℕ → L
  ih x y = b1 l y x
  ih2 : ℕ → ℕ → L
  ih2 y x = b1 r (plus x a) y

b1-a : b1 tB n2 n3 ≡ (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) nil))))))))))))))))))))))))))))))
b1-a = refl

-- a name for a call whose argument is a name for a call
b2 : T → ℕ → ℕ
b2 (lf v) a = plus v (plus a a)
b2 (node l r) a = outer n1
  where
  inner : ℕ → ℕ
  inner x = b2 r (plus x a)
  outer : ℕ → ℕ
  outer y = b2 l (inner (suc y))

b2-a : b2 tB n2 ≡ (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
b2-a = refl

-- a name partially applied
b3 : T → ℕ → ℕ → L
b3 (lf v) a b = cons v (cons a (cons b nil))
b3 (node l r) a b = app (mapL (ih a) (cons n4 (cons n5 nil))) (mapL ih′ (cons b nil))
  where
  ih : ℕ → ℕ → L
  ih x y = b3 l y x
  ih′ : ℕ → L
  ih′ = b3 r a

b3-a : b3 tB n2 n3 ≡ (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc zero) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) nil)))))))))))))))))))))
b3-a = refl

-- hidden arguments of a name for a call
b4 : T → {a : ℕ} → {b : ℕ} → L
b4 (lf v) {a} {b} = cons v (cons a (cons b nil))
b4 (node l r) {a} {b} = app (ih {b} {a}) (ih {n1} {b})
  where
  ih : {x y : ℕ} → L
  ih {x} {y} = b4 l {y} {x}

b4-a : b4 tB {n2} {n3} ≡ (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc zero) nil))))))))))))
b4-a = refl
