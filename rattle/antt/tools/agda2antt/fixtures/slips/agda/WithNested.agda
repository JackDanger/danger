-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A 'with' nested in a with-clause, whose inner branches call the function back. Agda makes
-- one function for each 'with'; the inner one is lifted over the OUTER with-clause's variables
-- and is called by the outer function only (src/withs.rs; fixtures/slips/README.md)
module WithNested where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

even? : ℕ → Bool
even? zero          = true
even? (suc zero)    = false
even? (suc (suc n)) = even? n

data T : Set where
  lf   : ℕ → T
  node : T → T → T

-- (a) two levels; both matched values are Booleans, so no with-clause binds a variable: the inner
-- function's arguments are the clause's variables and its own matched value only
nest : T → ℕ → ℕ → ℕ
nest (lf v)     a b = plus v (plus (dbl a) b)
nest (node l r) a b with even? a
nest (node l r) a b | true with even? b
nest (node l r) a b | true | true  = nest l (suc a) b
nest (node l r) a b | true | false = dbl (nest r a (suc b))
nest (node l r) a b | false = suc (nest r (suc a) b)

data Maybe′ : Set where
  none : Maybe′
  some : ℕ → Maybe′

pred? : ℕ → Maybe′
pred? zero    = none
pred? (suc n) = some n

-- (b) the outer with-clause BINDS a variable, k, which the inner matched value and the inner
-- branches use: the inner function is lifted over the clause's variables and k
step : T → ℕ → ℕ
step (lf v)     a = plus v a
step (node l r) a with pred? a
step (node l r) a | none = step l (suc a)
step (node l r) a | some k with even? k
step (node l r) a | some k | true  = plus k (step l k)
step (node l r) a | some k | false = dbl (step r (suc k))

-- (c) three levels
deep3 : T → ℕ → ℕ → ℕ → ℕ
deep3 (lf v)     a b c = plus v (plus (dbl a) (plus (dbl (dbl b)) (dbl (dbl (dbl c)))))
deep3 (node l r) a b c with even? a
deep3 (node l r) a b c | false = suc (deep3 l (suc a) b c)
deep3 (node l r) a b c | true with even? b
deep3 (node l r) a b c | true | false = dbl (deep3 r a (suc b) c)
deep3 (node l r) a b c | true | true with even? c
deep3 (node l r) a b c | true | true | true  = deep3 l a b (suc c)
deep3 (node l r) a b c | true | true | false = plus c (deep3 r a b c)

-- (d) only the INNER function calls 'inner' back: the outer one reaches it through the inner
inner : T → ℕ → ℕ → ℕ
inner (lf v)     a b = plus v (plus a (dbl b))
inner (node l r) a b with even? a
inner (node l r) a b | false = plus a b
inner (node l r) a b | true with even? b
inner (node l r) a b | true | true  = inner l (suc a) b
inner (node l r) a b | true | false = dbl (inner r a (suc b))

-- (e) the inner matched value is itself the recursive call
again : T → ℕ → ℕ
again (lf v)     a = plus v a
again (node l r) a with even? a
again (node l r) a | false = suc (again r (suc a))
again (node l r) a | true with again l (suc a)
again (node l r) a | true | zero  = a
again (node l r) a | true | suc k = plus k (again r k)

-- (f) three levels, and only the INNERMOST function calls 'only3' back: of these functions the
-- middle one calls the innermost only, and reaches its own caller through it and 'only3'
only3 : T → ℕ → ℕ → ℕ → ℕ
only3 (lf v)     a b c = plus v (plus a (plus (dbl b) (dbl (dbl c))))
only3 (node l r) a b c with even? a
only3 (node l r) a b c | false = a
only3 (node l r) a b c | true with even? b
only3 (node l r) a b c | true | false = b
only3 (node l r) a b c | true | true with even? c
only3 (node l r) a b c | true | true | true  = only3 l (suc a) b c
only3 (node l r) a b c | true | true | false = dbl (only3 r a b (suc c))

one two three four five six seven eight : ℕ
one   = suc zero
two   = suc one
three = suc two
four  = suc three
five  = suc four
six   = suc five
seven = suc six
eight = suc seven

-- 0 and 0 are even: nest (lf 1) 1 0 = 1 + (2 + 0) = 3
nest-it : nest (node (lf one) (lf two)) zero zero ≡ three
nest-it = refl

-- 0 is even, 1 is odd: dbl (nest (lf 2) 0 2) = dbl 4 = 8
nest-it′ : nest (node (lf one) (lf two)) zero one ≡ eight
nest-it′ = refl

-- 1 is odd: 1 + nest (lf 2) 2 0 = 1 + (2 + 4) = 7
nest-odd : nest (node (lf one) (lf two)) one zero ≡ seven
nest-odd = refl

-- pred? 0 = none: step (lf 1) 1 = 2
step-it : step (node (lf one) (lf two)) zero ≡ two
step-it = refl

-- pred? 3 = some 2, 2 is even: 2 + step (lf 1) 2 = 2 + 3 = 5
step-it′ : step (node (lf one) (lf two)) three ≡ five
step-it′ = refl

-- pred? 2 = some 1, 1 is odd: dbl (step (lf 2) 2) = dbl 4 = 8
step-odd : step (node (lf one) (lf two)) two ≡ eight
step-odd = refl

-- 0, 0, 0 even: deep3 (lf 1) 0 0 1 = 1 + (0 + (0 + 8)) = 9
deep3-it : deep3 (node (lf one) (lf two)) zero zero zero ≡ suc eight
deep3-it = refl

-- 0, 0 even, 1 odd: 1 + deep3 (lf 2) 0 0 1 = 1 + (2 + 8) = 11
deep3-it′ : deep3 (node (lf one) (lf two)) zero zero one ≡ suc (dbl five)
deep3-it′ = refl

-- 0 even, 1 odd: dbl (deep3 (lf 2) 0 2 0) = dbl (2 + (0 + (8 + 0))) = 20
deep3-b : deep3 (node (lf one) (lf two)) zero one zero ≡ dbl (dbl five)
deep3-b = refl

-- 1 odd: 1 + deep3 (lf 1) 2 0 0 = 1 + (1 + 4) = 6
deep3-a : deep3 (node (lf one) (lf two)) one zero zero ≡ six
deep3-a = refl

-- 0 and 0 are even: inner (lf 1) 1 0 = 1 + (1 + 0) = 2
inner-it : inner (node (lf one) (lf two)) zero zero ≡ two
inner-it = refl

-- 0 is even, 1 is odd: dbl (inner (lf 2) 0 2) = dbl (2 + (0 + 4)) = 12
inner-it′ : inner (node (lf one) (lf two)) zero one ≡ dbl six
inner-it′ = refl

-- 1 is odd: 1 + 5 = 6
inner-odd : inner (node (lf one) (lf two)) one five ≡ six
inner-odd = refl

-- 0 is even: again (lf 1) 1 = 2 = suc 1, so 1 + again (lf 2) 1 = 1 + 3 = 4
again-it : again (node (lf one) (lf two)) zero ≡ four
again-it = refl

-- 1 is odd: 1 + again (lf 2) 2 = 5
again-odd : again (node (lf zero) (lf two)) one ≡ five
again-odd = refl

-- 0, 0, 0 even: only3 (lf 1) 1 0 0 = 1 + (1 + 0) = 2
only3-it : only3 (node (lf one) (lf two)) zero zero zero ≡ two
only3-it = refl

-- 0, 0 even, 1 odd: dbl (only3 (lf 2) 0 0 2) = dbl (2 + (0 + (0 + 8))) = 20
only3-it′ : only3 (node (lf one) (lf two)) zero zero one ≡ dbl (dbl five)
only3-it′ = refl

-- 0 even, 1 odd: b = 1
only3-b : only3 (node (lf one) (lf two)) zero one zero ≡ one
only3-b = refl
