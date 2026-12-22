-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- reject/clauses/ElimNotFlatMatchesAFieldThatAnIndexEquationTies by its remedy: the five functions by clauses, where `m` is the function's own
-- argument, and a pattern on the field that the equation ties to it splits it (matches §4.7).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

data Vex (A : Type 0) : ℕ → Type 0 where
  vnil : Vex A zero
  vcons : (n : ℕ) → A → Vex A n → Vex A (suc n)

data P : (m : ℕ) → Vec ℕ (suc m) → Type 0 where
  p : (m : ℕ) → (v : Vec ℕ (suc m)) → P m v

abbrev f : (m : ℕ) → Vec ℕ (suc m) → ℕ
f m (cons {n = zero} x xs) = x
f m (cons {n = suc k} x xs) = k

abbrev fx : (m : ℕ) → Vex ℕ (suc m) → ℕ
fx m (vcons zero x xs) = x
fx m (vcons (suc k) x xs) = k

-- two matches down the field
abbrev deeper : (m : ℕ) → Vec ℕ (suc m) → ℕ
deeper m (cons {n = zero} x xs) = x
deeper m (cons {n = suc zero} x xs) = x
deeper m (cons {n = suc (suc k)} x xs) = k

-- a match by index equations BENEATH the match on the field: the unifier looks at the definitions from above after each of its steps, and
-- must move none of them
abbrev beneath : (m : ℕ) → Vec ℕ (suc m) → ℕ
beneath m (cons {n = zero} x xs) = x
beneath m (cons {n = suc k} x (cons y ys)) = y

-- a goal that depends on the variable and on the scrutinee
abbrev g : (m : ℕ) → (v : Vec ℕ (suc m)) → P m v
g m (cons {n = zero} x xs) = p zero (cons x xs)
g m (cons {n = suc k} x xs) = p (suc k) (cons x xs)

abbrev one : ℕ
one = suc zero

abbrev two : ℕ
two = suc one

abbrev v3 : Vec ℕ (suc two)
v3 = cons zero (cons zero (cons zero nil))

-- 2 (the head), 0, 1, 0, 0, 2 (the head), 1 (the second)
abbrev «use» : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
«use» = (f zero (cons two nil), f one (cons zero (cons zero nil)), f two v3, fx one (vcons one zero (vcons zero zero vnil)), deeper two v3, beneath zero (cons two nil), beneath one (cons zero (cons one nil)))
