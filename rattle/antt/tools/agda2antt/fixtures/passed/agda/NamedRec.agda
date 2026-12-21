-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module NamedRec where
open import Pre

-- a top-level function called 'rec', of the very type of the argument that is passed in
rec : ℕ → L
rec x = cons x (cons x (cons x nil))

a1 : T → ℕ → L
a1 (lf v) a = cons v (cons a nil)
a1 (node l r) a = go (suc a) a
  where
  go : ℕ → ℕ → L
  go x zero = app (rec x) (a1 l x)
  go x (suc y) = app (a1 l y) (rec y)

a1-a : a1 tB n2 ≡ (cons (suc zero) (cons zero (cons zero (cons zero (cons zero (cons (suc zero) (cons (suc zero) (cons (suc zero) nil))))))))
a1-a = refl
a1-b : a1 tB zero ≡ (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons (suc zero) (cons zero (cons zero (cons zero (cons zero nil))))))))
a1-b = refl

rec1 rec2 : ℕ → L
rec1 x = cons x nil
rec2 x = cons x (cons x nil)

a2 : T → ℕ → L
a2 (lf v) a = cons v (cons a nil)
a2 (node l r) a = go (suc a) a
  where
  go : ℕ → ℕ → L
  go x zero = app (rec2 x) (app (a2 l x) (a2 r x))
  go x (suc y) = app (a2 r y) (app (rec1 y) (a2 l x))

a2-a : a2 tB n2 ≡ (cons (suc (suc (suc zero))) (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) nil))))))))
a2-a = refl
a2-b : a2 tB zero ≡ (cons (suc zero) (cons (suc zero) (cons (suc (suc zero)) (cons zero (cons zero (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) nil)))))))))
a2-b = refl

-- a top-level value called 'e', of the matched type
e : Tri
e = two n4 n5

tri→ℕ : Tri → ℕ
tri→ℕ (one x) = x
tri→ℕ (two x y) = plus x (plus y y)
tri→ℕ (three x y z) = z

a3 : T → ℕ → ℕ → L
a3 (lf v) a b = cons v (cons a (cons b nil))
a3 (node l r) a b with mkTri a b
... | one x = a3 l x (tri→ℕ e)
... | two x y = app (a3 l y (tri→ℕ e)) (a3 r x y)
... | three x y z = a3 r (tri→ℕ e) z

a3-a : a3 tB n1 n2 ≡ (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))))))) (cons (suc (suc (suc zero))) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) nil))))))
a3-a = refl
a3-b : a3 tB zero n2 ≡ (cons (suc (suc zero)) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))) nil)))
a3-b = refl
a3-c : a3 tB n3 n2 ≡ (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))) (cons (suc (suc (suc (suc (suc (suc zero)))))) nil)))
a3-c = refl

-- a top-level value named as the parent's binder of a place made general
k : ℕ
k = n5

a4 : T → (k : ℕ) → ℕ → L
a4 (lf v) j zero = cons v (cons j nil)
a4 (lf v) j (suc b) = cons v (cons j (cons b nil))
a4 (node l r) j b = go j (suc j)
  where
  go : ℕ → ℕ → L
  go x y = app (a4 l x k) (a4 l y k)

a4-a : a4 tB n1 n2 ≡ (cons (suc zero) (cons (suc zero) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc zero)) (cons (suc (suc (suc (suc zero)))) (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) nil))))))))))))
a4-a = refl

-- a helper named as an imported function of its own type, which the parent's other clause uses
a5 : T → ℕ → ℕ
a5 (lf v) a = plus v (plus a a)
a5 (node l r) a = plus′ (Pre.plus a n1) n2
  where
  plus′ : ℕ → ℕ → ℕ
  plus′ x y = Pre.plus (a5 l x) (Pre.plus (a5 r y) (a5 r y))

a5-a : a5 tB n1 ≡ (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))))))))))))
a5-a = refl
