-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What the other modules use. All of it is admitted.
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Bool : Type 0 where
  true : Bool
  false : Bool

pub data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

pub data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

pub data Ring : Type 0 where
  here : Ring
  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]

pub data Quo : Type 0 where
  cls : ℕ → Quo
  glue : (a b : ℕ) (i : 𝕀) → Quo [ i = 0 ↦ cls a | i = 1 ↦ cls b ]

pub data One : Type 0 where
  one : One

pub data Two (a b : ℕ) : Type 0 where
  two : Two a b

pub data Pair : Type 0 where
  pair : ℕ → ℕ → Pair

pub record Pt : Type 0 where
  pub x : ℕ
  pub y : ℕ

pub record Sig : Type 0 where
  pub n : ℕ
  pub v : Vec ℕ n

abbrev pub U : Type 0
U = Unit {0}

abbrev pub Line : Type 0
Line = (i : 𝕀) → ℕ [ ]

abbrev pub K : ℕ → ℕ → ℕ
K a b = a

abbrev pub idn : ℕ → ℕ
idn a = a

abbrev pub idm : ℕ → ℕ
idm a = a

abbrev pub s : ℕ → ℕ
s n = suc n

abbrev pub pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev pub nil_or : ℕ → ℕ
nil_or zero = zero
nil_or (suc n) = zero

abbrev pub dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev pub add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev pub cond : Bool → ℕ → ℕ → ℕ
cond true a b = a
cond false a b = b

abbrev pub and : Bool → Bool → Bool
and true y = y
and false y = false

abbrev pub len : List ℕ → ℕ
len nil = zero
len (cons a l) = suc (len l)

abbrev pub app : List ℕ → List ℕ → List ℕ
app nil k = k
app (cons a l) k = cons a (app l k)

abbrev pub take : ℕ → List ℕ → List ℕ
take zero l = nil
take (suc n) nil = nil
take (suc n) (cons a l) = cons a (take n l)

abbrev pub get_or : List ℕ → ℕ → ℕ → ℕ
get_or nil i d = d
get_or (cons a l) zero d = a
get_or (cons a l) (suc i) d = get_or l i d

abbrev pub vlen : (n : ℕ) → Vec ℕ n → ℕ
vlen _ vnil = zero
vlen _ (vcons a v) = suc (vlen _ v)

abbrev pub wind : Ring → ℕ
wind here = zero
wind (round i) = zero

abbrev pub F : ℕ → Type 0
F zero = ℕ → ℕ
F (suc n) = ℕ

abbrev pub T : Bool → Type 0
T true = U
T false = ℕ

abbrev pub Drops : ℕ → Type 0
Drops n = ℕ

pub data D (n : ℕ) (x : F n) : Type 0 where
  d : D n x

abbrev pub first : ℕ × ℕ → ℕ
first p = p.0

abbrev pub both : ℕ → ℕ → ℕ × ℕ
both a b = (a, b)

abbrev pub at : (ℕ → ℕ) → ℕ → ℕ
at f a = f a

abbrev pub feed : ℕ → (ℕ → ℕ) → ℕ
feed a = λ g. g a

abbrev pub through : (U → ℕ) → (ℕ → U) → ℕ → ℕ
through g f a = g (f a)

abbrev pub glued : ℕ → ℕ → 𝕀 → Quo
glued a b i = glue a b i

abbrev pub to_unit : Bool → U
to_unit true = tt
to_unit false = tt

abbrev pub pick : Bool → ℕ → ℕ
pick true = λ a. suc a
pick false = λ a. zero

abbrev pub ph {ℓ} : ℕ
ph = zero

unfoldable pub shut : ℕ → ℕ
shut n = zero

unfoldable pub shut_id : ℕ → ℕ
shut_id n = n

unfoldable pub shut_s : ℕ → ℕ
shut_s n = suc n

pub shut_l : ℕ → List ℕ
shut_l n = nil

axiom pub ax : ℕ → ℕ

abbrev pub idf {ℓ} : {A : Type ℓ} → A → A
idf a = a

abbrev pub id0 : {A : Type 0} → A → A
id0 a = a

abbrev pub drop0 : {A : Type 0} → A → ℕ
drop0 a = zero

abbrev pub apply : {A B : Type 0} → (A → B) → A → B
apply f a = f a
