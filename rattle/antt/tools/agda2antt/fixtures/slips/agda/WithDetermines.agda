-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A 'with' whose branch matches 'refl' and so DETERMINES a variable of the parent's clause, or
-- matches a constructor on one. The with-function has that variable, and every variable whose
-- type mentions it, as arguments OF ITS OWN (src/withs.rs stays_own; fixtures/slips/README.md)
module WithDetermines where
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

data Cmp (i n : ℕ) : Set where
  differ : Cmp i n
  same   : i ≡ n → Cmp i n

-- a comparison that computes. (Its own 'with' makes no cycle: the recursive call is the
-- matched value, and the function Agda makes for the 'with' does not call 'cmp'.)
cmp : (i n : ℕ) → Cmp i n
cmp zero    zero    = same refl
cmp zero    (suc n) = differ
cmp (suc i) zero    = differ
cmp (suc i) (suc n) with cmp i n
... | differ    = differ
... | same refl = same refl

-- (a) 'same refl' determines the clause's LAST variable, n (n ≔ i, on the equality's index
-- side): the with-function keeps n as an argument of its own and takes l, r and i from the
-- clause
reach : T → ℕ → ℕ → ℕ
reach (lf v)     i n = plus v (plus (dbl i) n)
reach (node l r) i n with cmp i n
... | differ    = reach l i (suc n)
... | same refl = suc (reach r i i)

data Tag (i : ℕ) : Set where
  tag : ℕ → Tag i

untag : {i : ℕ} → Tag i → ℕ
untag (tag m) = m

retag : {i j : ℕ} → Tag i → Tag j
retag (tag m) = tag m

-- (b) n stands BEFORE i, so 'same refl' determines i (i ≔ n, on the equality's parameter side),
-- in the MIDDLE of the clause's variables; h's type mentions i, d's does not: the with-function
-- keeps i and h and takes l, r, n and d. The weights (v + 2n + 4i + 8d + 16h) tell exchanges apart
span : T → (n i d : ℕ) → Tag i → ℕ
span (lf v)     n i d h =
  plus v (plus (dbl n) (plus (dbl (dbl i)) (plus (dbl (dbl (dbl d))) (dbl (dbl (dbl (dbl (untag h))))))))
span (node l r) n i d h with cmp i n
... | differ    = span l n (suc i) d (retag h)
... | same refl = suc (span r n n d h)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

data Chain : ℕ → Set where
  stop : Chain zero
  link : {m m′ : ℕ} (c : Chain m) (e : suc m ≡ m′) → Chain m′

-- what 'e' says, as a pair of a number and an equation about m′
inv : {m m′ : ℕ} → suc m ≡ m′ → Σ′ ℕ (λ k → suc k ≡ m′)
inv {m} e = m , e

-- (c) two matched values; 'refl' inside a declared pair's pattern determines the HIDDEN m′
-- (m′ ≔ suc k), which stands BEFORE the recursive field c; e's type mentions m′: the
-- with-function keeps m′ and e and takes m, c and a
weigh : {m′ : ℕ} → Chain m′ → ℕ → ℕ
weigh stop       a = a
weigh (link c e) a with inv e | even? a
... | k , refl | true  = plus (dbl k) (weigh c (suc a))
... | k , refl | false = suc (weigh c a)

-- (d) a with-clause MATCHES on a variable of the parent's clause, b, by its constructors: the
-- with-function keeps b as an argument of its own and takes l, r and a from the clause
tilt : T → Bool → ℕ → ℕ
tilt (lf v)     b     a = plus v a
tilt (node l r) b     a with even? a
tilt (node l r) true  a | true  = tilt l false (suc a)
tilt (node l r) false a | true  = dbl (tilt r true (suc a))
tilt (node l r) b     a | false = suc (tilt r b (suc a))

one two three four five six : ℕ
one   = suc zero
two   = suc one
three = suc two
four  = suc three
five  = suc four
six   = suc five

-- 1 ≠ 2: reach (lf 1) 1 3 = 1 + (2 + 3) = 6
reach-it : reach (node (lf one) (lf five)) one two ≡ six
reach-it = refl

-- 2 = 2 twice: 2 + reach (lf 3) 2 2 = 2 + (3 + (4 + 2)) = 11
reach-it′ : reach (node (lf one) (node (lf two) (lf three))) two two ≡ suc (dbl five)
reach-it′ = refl

-- 0 ≠ 1: span (lf 1) 1 1 1 (tag 1) = 1 + 2 + 4 + 8 + 16 = 31
span-it : span (node (lf one) (lf zero)) one zero one (tag one) ≡ suc (dbl (plus (dbl five) five))
span-it = refl

-- 1 = 1: 1 + span (lf 2) 1 1 0 (tag 1) = 1 + (2 + 2 + 4 + 0 + 16) = 25
span-it′ : span (node (lf one) (lf two)) one one zero (tag one) ≡ suc (dbl (dbl six))
span-it′ = refl

c1 : Chain one
c1 = link stop refl

c2 : Chain two
c2 = link c1 refl

-- a = 0 is even, k = 1: 2 + weigh c1 1; 1 is odd: 1 + weigh stop 1 = 2; together 4
weigh-it : weigh c2 zero ≡ four
weigh-it = refl

-- a = 1 is odd: 1 + weigh c1 1 = 3
weigh-it′ : weigh c2 one ≡ three
weigh-it′ = refl

-- a = 0 is even, b = true: tilt (lf 1) false 1 = 2
tilt-it : tilt (node (lf one) (lf two)) true zero ≡ two
tilt-it = refl

-- a = 0 is even, b = false: dbl (tilt (lf 2) true 1) = 6
tilt-it′ : tilt (node (lf one) (lf two)) false zero ≡ six
tilt-it′ = refl

-- a = 1 is odd: 1 + tilt (lf 2) true 2 = 5
tilt-odd : tilt (node (lf one) (lf two)) true one ≡ five
tilt-odd = refl
