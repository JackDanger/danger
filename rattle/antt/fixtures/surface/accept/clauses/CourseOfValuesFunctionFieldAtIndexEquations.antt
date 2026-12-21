-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A call through a FUNCTION-VALUED field at a course-of-values memo node whose own match has index equations
-- (matches §11.7; see also InfinitaryCallAtIndexEquations): the memo's component for such a field takes
-- the field's own arguments first, then the node's members, and `fo n (g zero)` is that component.
-- `fq`: the field's type depends on its argument. `fr`: a field of two arguments whose second domain names
-- the first and whose index names the second (values by hand).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

data O : (x : ℕ) → Type 0 where
  ol : (m : ℕ) → O (double m)
  os : {n : ℕ} → (x : O n) → O n
  olim : {n : ℕ} → (g : ℕ → O n) → O n

abbrev fo : (n : ℕ) → (x : O n) → ℕ
fo _ (ol m) = m
fo n (os (ol m)) = zero
fo n (os (os o)) = suc (fo n o)
fo n (os (olim g)) = zero
fo n (olim g) = suc (fo n (g zero))

abbrev three : ℕ
three = suc (suc (suc zero))

abbrev k3 : ℕ → O (double three)
k3 z = os (os (ol three))

data Fin : (x : ℕ) → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → (i : Fin n) → Fin (suc n)

abbrev toN : {n : ℕ} → Fin n → ℕ
toN fz = zero
toN (fs i) = suc (toN i)

-- the field's result index depends on the field's own argument
data Q : (x : ℕ) → Type 0 where
  ql : (m : ℕ) → Q (double m)
  qs : {n : ℕ} → (x : Q n) → Q n
  qlim : (g : (k : ℕ) → Q (double k)) → Q zero

abbrev kq : (k : ℕ) → Q (double k)
kq zero = ql zero
kq (suc k) = qs (qs (qs (qs (ql (suc k)))))

abbrev two : ℕ
two = suc (suc zero)

abbrev fq : (n : ℕ) → (x : Q n) → ℕ
fq _ (ql m) = m
fq n (qs (ql m)) = zero
fq n (qs (qs o)) = suc (fq n o)
fq n (qs (qlim g)) = zero
fq _ (qlim g) = plus (fq (double two) (g two)) (fq (double zero) (g zero))

-- two arguments: the second's type names the first, and the index names the second
data R : (x : ℕ) → Type 0 where
  rl : (m : ℕ) → R (double m)
  rs : {n : ℕ} → (x : R n) → R n
  rup : {n : ℕ} → (x : R n) → R (suc n)
  rlim : {n : ℕ} → (g : (k : ℕ) → (j : Fin (suc k)) → R (plus (toN j) n)) → R n

abbrev six : ℕ
six = double three

abbrev el : (a : ℕ) → R (plus a six)
el zero = rs (rs (rl three))
el (suc a) = rup (rs (rs (el a)))

abbrev kr : (k : ℕ) → (j : Fin (suc k)) → R (plus (toN j) six)
kr k j = el (toN j)

abbrev fr : (n : ℕ) → (x : R n) → ℕ
fr _ (rl m) = m
fr n (rs (rl m)) = zero
fr n (rs (rs o)) = suc (fr n o)
fr n (rs (rup o)) = zero
fr n (rs (rlim g)) = zero
fr _ (rup {n} o) = suc (suc (fr n o))
fr n (rlim g) = plus (fr n (g zero fz)) (double (fr (suc n) (g (suc zero) (fs fz))))

-- 5 + 4 + 18:
-- fo 6 (olim k3) = suc (fo 6 (os (os (ol 3)))) = suc (suc (fo 6 (ol 3))) = suc (suc 3) = 5;
-- fq 0 (qlim kq) = fq 4 (kq 2) + fq 0 (kq 0) = suc (suc 2) + 0 = 4;
-- fr 6 (rlim kr) = fr 6 (el 0) + double (fr 7 (el 1)) = 4 + double (suc (suc (suc 4))) = 4 + 14 = 18
abbrev results : ℕ
results = plus (fo (double three) (olim k3)) (plus (fq zero (qlim kq)) (fr six (rlim kr)))
