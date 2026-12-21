-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HypArgs where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

data Q : ℕ → Set where
  q0 : (k : ℕ) → Q k

-- a leaf carries a number; the family is indexed, so that the functions below are printed by
-- clauses with a where block
data P (A : Set) : ℕ → Set where
  pl : ℕ → P A zero
  pn : {m : ℕ} → (ℕ → P A m) → P A (suc m)

-- Each function below has a where-helper that calls it back through the field of 'pn', and a
-- parameter of the matched type that depends on one of the function's arguments in a way the
-- converter can read off the dump for certain: antt's induction hypothesis fixes that argument,
-- so the emitted calls leave it out. The argument k, which nothing fixes, is varied by the body's
-- call, and a leaf's value weighs every argument differently.

-- a one-clause name that KEEPS its argument: 'D n' unfolds to 'Q n'
D : ℕ → Set
D n = Q n

de : (n : ℕ) → (k : ℕ) → {m : ℕ} → P (D n) m → ℕ → ℕ
de n k (pl v) a = plus (dbl v) (plus (dbl (dbl n)) (plus (dbl (dbl (dbl k))) a))
de n k (pn f) a = plus (de n (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = de n k (f i) (suc a)

-- de 1 1 (pn pl) 0 = de 1 2 (pl 1) 0 + de 1 1 (pl 2) 1 = (2 + 4 + 16 + 0) + (4 + 4 + 8 + 1) = 39
de-it : de (suc zero) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
de-it = refl

-- a field of a variable, at a record WITH a parameter (reflection does not show the record's
-- parameters at the projection: the field's type is read at the variable's type)
record Bx (A : Set) : Set where
  constructor bx
  field
    unbox : A

fq : (r : Bx ℕ) → (k : ℕ) → {m : ℕ} → P (Q (Bx.unbox r)) m → ℕ → ℕ
fq r k (pl v) a = plus (dbl v) (plus (dbl (dbl (Bx.unbox r))) (plus (dbl (dbl (dbl k))) a))
fq r k (pn f) a = plus (fq r (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fq r k (f i) (suc a)

fq-it : fq (bx (suc zero)) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
fq-it = refl

-- a variable whose type is a NAME for a function type, applied
Op : Set
Op = ℕ → ℕ

fo : (g : Op) → (n : ℕ) → (k : ℕ) → {m : ℕ} → P (Q (g n)) m → ℕ → ℕ
fo g n k (pl v) a = plus (dbl v) (plus (dbl (dbl (g n))) (plus (dbl (dbl (dbl k))) a))
fo g n k (pn f) a = plus (fo g n (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fo g n k (f i) (suc a)

fo-it : fo suc zero (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
fo-it = refl

-- a variable whose type is a universe's decoding, stuck on a variable code: a stuck type has no
-- η-law, so two variables of it differ
data Code : Set where
  cn : Code
  cb : Code

El : Code → Set
El cn = ℕ
El cb = Bool

data WE : (c : Code) → El c → Set where
  we : (c : Code) → (x : El c) → WE c x

fe : (c : Code) → (x : El c) → (k : ℕ) → {m : ℕ} → P (WE c x) m → ℕ → ℕ
fe c x k (pl v) a = plus (dbl v) (plus (dbl (dbl (dbl k))) a)
fe c x k (pn f) a = plus (fe c x (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fe c x k (f i) (suc a)

-- fe cn 1 1 (pn pl) 0 = (2 + 16 + 0) + (4 + 8 + 1) = 31
fe-it : fe cn (suc zero) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (suc zero))))) (plus (dbl (dbl (dbl (suc zero)))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero)))))
fe-it = refl

-- a variable whose type is a FIELD of a variable structure ('x : Car M'), bare and under a
-- one-clause name for it ('x : typ M'): a stuck type too
record Mg : Set₁ where
  constructor mg
  field
    Car : Set
    pt  : Car

data WC (M : Mg) : Mg.Car M → Set where
  wc : (x : Mg.Car M) → WC M x

fc : (M : Mg) → (x : Mg.Car M) → (k : ℕ) → {m : ℕ} → P (WC M x) m → ℕ → ℕ
fc M x k (pl v) a = plus (dbl v) (plus (dbl (dbl (dbl k))) a)
fc M x k (pn f) a = plus (fc M x (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fc M x k (f i) (suc a)

fc-it : fc (mg ℕ zero) (suc zero) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (suc zero))))) (plus (dbl (dbl (dbl (suc zero)))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero)))))
fc-it = refl

typ : Mg → Set
typ M = Mg.Car M

data WT (M : Mg) : typ M → Set where
  wt : (x : typ M) → WT M x

ft : (M : Mg) → (x : typ M) → (k : ℕ) → {m : ℕ} → P (WT M x) m → ℕ → ℕ
ft M x k (pl v) a = plus (dbl v) (plus (dbl (dbl (dbl k))) a)
ft M x k (pn f) a = plus (ft M x (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = ft M x k (f i) (suc a)

ft-it : ft (mg ℕ zero) (suc zero) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (suc zero))))) (plus (dbl (dbl (dbl (suc zero)))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero)))))
ft-it = refl

-- a field of a variable whose type is written through a NAME for the record applied
BN : Set
BN = Bx ℕ

fb : (r : BN) → (k : ℕ) → {m : ℕ} → P (Q (Bx.unbox r)) m → ℕ → ℕ
fb r k (pl v) a = plus (dbl v) (plus (dbl (dbl (Bx.unbox r))) (plus (dbl (dbl (dbl k))) a))
fb r k (pn f) a = plus (fb r (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = fb r k (f i) (suc a)

fb-it : fb (bx (suc zero)) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
fb-it = refl

-- an indexed value together with its index: 'len n v' is stuck on v, and n is fixed through v's
-- type whatever 'len' does with n
data Vec : ℕ → Set where
  nil  : Vec zero
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)

len : (n : ℕ) → Vec n → ℕ
len .zero    nil         = zero
len .(suc _) (cons x xs) = suc (len _ xs)

rl : (n : ℕ) → (v : Vec n) → (k : ℕ) → {m : ℕ} → P (Q (len n v)) m → ℕ → ℕ
rl n v k (pl w) a = plus (dbl w) (plus (dbl (dbl (len n v))) (plus (dbl (dbl (dbl k))) a))
rl n v k (pn f) a = plus (rl n v (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = rl n v k (f i) (suc a)

rl-it : rl (suc zero) (cons zero nil) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (dbl (suc zero)))))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero))))
rl-it = refl

-- a variable whose type is a one-clause name for a function type into a data type ('DecEq'): a
-- type with content, read through the name
data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : Dec A

DecEq : Set → Set
DecEq A = (x y : A) → Dec (x ≡ y)

data WD (A : Set) : DecEq A → Set where
  wd : (eq : DecEq A) → WD A eq

dq : (A : Set) → (eq : DecEq A) → (k : ℕ) → {m : ℕ} → P (WD A eq) m → ℕ → ℕ
dq A eq k (pl v) a = plus (dbl v) (plus (dbl (dbl (dbl k))) a)
dq A eq k (pn f) a = plus (dq A eq (suc k) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = dq A eq k (f i) (suc a)

dq-it : dq ℕ (λ x y → no) (suc zero) (pn pl) zero ≡ plus (dbl (dbl (dbl (dbl (suc zero))))) (plus (dbl (dbl (dbl (suc zero)))) (plus (dbl (dbl (suc zero))) (suc (suc (suc zero)))))
dq-it = refl
