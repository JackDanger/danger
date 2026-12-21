-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Matches inside a declared pair that the converter judges CASE BY CASE (src/uncurry.rs,
-- matches_solvable): where a clause has constructors at earlier arguments, antt meets the
-- component at the type with those constructors in it
module PairClause where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

data Fin : ℕ → Set where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

data ⊥ : Set where
data ⊤ : Set where
  tt : ⊤

T : Bool → Set
T true  = ⊤
T false = ⊥

one two three four five : ℕ
one   = suc zero
two   = suc one
three = suc two
four  = suc three
five  = suc four

-- (a) a CONSTRUCTOR's pattern at a type that is a data type only at each clause's own patterns:
-- 'T b' is ⊤ where the clause has 'true' at b, and empty where it has 'false'
tf : (b : Bool) → Σ′ ℕ (λ _ → T b) → ℕ → ℕ
tf true  (n , tt) k = plus n k
tf false (n , ()) k

tf-it : tf true (two , tt) three ≡ five
tf-it = refl

-- (b) membership in a list that an EARLIER argument's match makes empty or a cons: the index is a
-- plain variable in the type, and '[]' or 'y ∷ ys' where antt meets the component
mem : (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ ys) → ℕ
mem []       (y′ , ())
mem (y ∷ ys) (y′ , here)    = y
mem (y ∷ ys) (y′ , there m) = suc y′

mem-it : mem (one ∷ two ∷ []) (two , there here) ≡ three
mem-it = refl

-- (c) 'Fin n' where the clause has 'zero' at n: every constructor clashes there
fin : (n : ℕ) → Σ′ (Fin n) (λ _ → ℕ) → ℕ
fin zero    (() , k)
fin (suc n) (i , k) = plus n k

fin-it : fin three (fz , two) ≡ four
fin-it = refl

-- (d) every clause has a constructor at b and a VARIABLE at a: antt splits b and then solves
-- a ≔ dbl n, a variable that occurs nowhere else in the indices; in the 'false' clause that lets
-- antt come to the clash of 'true' with 'false'
dbl : ℕ → ℕ
dbl n = plus n n

data R : ℕ → Bool → Set where
  r1 : (n : ℕ) → R (dbl n) true
  r2 : (n : ℕ) → R n false

lone : (a : ℕ) (b : Bool) → Σ′ ℕ (λ _ → R a b) → ℕ
lone a true  (k , r1 n) = plus k n
lone a false (k , r2 _) = plus k a

-- 1 + 2 = 3
lone-it : lone four true (one , r1 two) ≡ three
lone-it = refl

-- 1 + 4 = 5
lone-it′ : lone four false (one , r2 four) ≡ five
lone-it′ = refl

data P′ : ℕ → Set where
  p0 : P′ zero
  ps : (n : ℕ) → P′ (suc n)

-- (e) one clause has a constructor at a; in the other Agda records the variable a as a DOT
-- ('.zero') once 'p0' forces it: no catch-all, so that clause is not read in the 'suc' branch
dot : (a : ℕ) → Σ′ ℕ (λ _ → P′ a) → ℕ
dot (suc m) (k , ps n) = plus k m
dot a       (k , p0)   = k

dot-it : dot three (one , ps two) ≡ three
dot-it = refl

dot-it′ : dot zero (five , p0) ≡ five
dot-it′ = refl

-- (f) Agda records m as a dot INSIDE the earlier argument's pattern ('suc .zero', 'suc .(suc n)')
-- once 'k1' or 'k2 n' forces it: antt sees a blank there, which this very match solves
data K1 : ℕ → Set where
  k1 : K1 (suc zero)
  k2 : (n : ℕ) → K1 (suc (suc n))

blank : (a : ℕ) → Σ′ ℕ (λ _ → K1 a) → ℕ
blank zero    (k , ())
blank (suc m) (k , k1)   = plus k m
blank (suc m) (k , k2 n) = plus n m

blank-it : blank one (four , k1) ≡ four
blank-it = refl

blank-it′ : blank three (four , k2 one) ≡ three
blank-it′ = refl

-- (g) a variable and constructors at the component in clauses that a LATER argument tells apart:
-- they never stand in one branch
apart : (a : ℕ) → Σ′ ℕ (λ _ → P′ a) → Bool → ℕ
apart a (k , x)    true  = k
apart a (k , p0)   false = suc k
apart a (k , ps n) false = n

apart-it : apart three (one , ps two) false ≡ two
apart-it = refl

apart-it′ : apart three (one , ps two) true ≡ one
apart-it′ = refl

-- (h) a RECORD's own pattern at an earlier field of the pair, and 'refl' at a type that holds a
-- projection of that field: the record's pattern refines nothing that antt sees
record Tri : Set where
  constructor tri
  field
    ta tb tc : ℕ

record Wit (X : ℕ) : Set where
  constructor wit
  field
    wt : Tri
    we : X ≡ suc (Tri.tb wt)

rp : ℕ → ℕ → ℕ
rp x a = go (suc a) (wit (tri x a (suc x)) refl)
  where
  go : (X : ℕ) → Wit X → ℕ
  go ._ (wit (tri p q r) refl) = plus p (plus q r)

-- 2 + (3 + 3) = 8
rp-it : rp two three ≡ plus five three
rp-it = refl

data R1 : ℕ → Bool → Set where
  q1 : (n : ℕ) → R1 (dbl n) true

-- (i) the absurd clause comes first and has a variable at a: Agda's case tree splits the Bool first,
-- so where the absurd pattern is met a is still a variable and takes 'dbl n'
first : (a : ℕ) → Bool → Σ′ ℕ (λ _ → R1 a false) → ℕ
first a       false (k , ())
first zero    true  (k , x)  = k
first (suc m) true  (k , x)  = m

-- (j) no clause has a constructor at a, so a is still a variable where the absurd pattern is met
plain : (a : ℕ) → Bool → Σ′ ℕ (λ _ → R1 a false) → ℕ
plain a true  (k , x)  = k
plain a false (k , ())

-- (k) an earlier matched argument has a among its type's PARAMETERS, not its indices: that match
-- solves nothing of a
data PR (a : ℕ) : Bool → Set where
  pt : PR a true
  pf : PR a false

param : (a : ℕ) → PR a true → Σ′ ℕ (λ _ → P′ a) → ℕ
param a pt (k , p0)   = k
param a pt (k , ps n) = n

param-it : param three pt (one , ps two) ≡ two
param-it = refl

-- (l) a variable beside a constructor at an argument of a plain data type: the emitter writes the
-- second clause out for 'false' (for 'true' the first clause takes it), and antt gets an exact tree
wide : Bool → Σ′ ℕ (λ _ → P′ zero) → ℕ
wide true (k , p0) = k
wide b    (k , p0) = suc k

wide-it : wide false (three , p0) ≡ plus three one
wide-it = refl
