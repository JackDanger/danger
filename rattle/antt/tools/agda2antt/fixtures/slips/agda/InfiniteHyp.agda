-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Recursion through a field that is a FUNCTION into the matched type ('size (lam h) = suc (size
-- (h zero))') where antt makes the match by index equations (here because a constructor's own
-- index is a stuck term, 'plus m n'). antt admits the written call, and the converter writes it.
module InfiniteHyp where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

data D : ℕ → ℕ → Set where
  leaf : {e : ℕ} → D e zero
  app  : {e m n : ℕ} → D e m → D e n → D e (plus m n)
  lam  : {e m : ℕ} → ((x : ℕ) → D (suc e) m) → D e (suc m)
  two  : {e m : ℕ} → ((x y : ℕ) → D e m) → D e m
  mix  : {e m : ℕ} → D e m → ((x : ℕ) → D e m) → D e (suc m)

size : {e m : ℕ} → D e m → ℕ
size leaf      = zero
size (app f a) = suc (plus (size f) (size a))
size (lam h)   = suc (size (h zero))
size (two h)   = suc (size (h zero (suc zero)))
-- (a direct field beside the function field: the call on it stays as written)
size (mix f h) = plus (size f) (size (h zero))

t : D zero (suc zero)
t = lam (λ x → two (λ y z → leaf))

size-it : size t ≡ suc (suc zero)
size-it = refl

u : D zero (suc (suc zero))
u = mix t (λ x → t)

size-mix : size u ≡ suc (suc (suc (suc zero)))
size-mix = refl

-- An indexed family whose constructors' own indices are all variables or constructors of
-- variables: antt makes the match without index equations and resolves the call through the
-- function field itself, so the clauses are printed as Agda has them (the one-'elim' form,
-- whose motive binds no index, is for unindexed types only: 'sz' below keeps it)
data Tr : ℕ → Set where
  tl : Tr zero
  tn : {m : ℕ} → (ℕ → Tr m) → Tr (suc m)

tsize : {m : ℕ} → Tr m → ℕ
tsize tl     = zero
tsize (tn h) = suc (tsize (h zero))

tsize-it : tsize (tn (λ _ → tl)) ≡ suc zero
tsize-it = refl

data W : Set where
  wl : W
  wn : (ℕ → W) → W

sz : W → ℕ
sz wl     = zero
sz (wn h) = suc (sz (h zero))

sz-it : sz (wn (λ _ → wl)) ≡ suc zero
sz-it = refl

-- The stuck term stands INSIDE a record's constructor in the index ('pr m (plus m n)'): the
-- converter cannot tell whether antt takes a record's constructor for a pattern, but the stuck
-- term under it settles that antt matches by index equations
record Pr : Set where
  constructor pr
  field
    p1 : ℕ
    p2 : ℕ

data Q : Pr → Set where
  ql : {m : ℕ} → Q (pr m zero)
  qa : {m n : ℕ} → Q (pr m n) → Q (pr m (plus m n))
  qn : {m n : ℕ} → (ℕ → Q (pr m n)) → Q (pr (suc m) n)

qsize : {i : Pr} → Q i → ℕ
qsize ql     = zero
qsize (qa x) = suc (qsize x)
qsize (qn h) = suc (qsize (h zero))

qsize-it : qsize (qn {zero} (λ _ → ql)) ≡ suc zero
qsize-it = refl

-- A parameter not passed as a variable in the FIRST index (the converter is unsure of it), the
-- stuck term in the SECOND: the stuck term decides across the indices
data QB (p : ℕ) : ℕ → ℕ → Set where
  b0 : QB p p zero
  b1 : {n : ℕ} → (ℕ → QB p p n) → QB p p (plus n n)

bsize : {a b : ℕ} → QB (suc zero) a b → ℕ
bsize b0     = zero
bsize (b1 h) = suc (bsize (h zero))

bsize-it : bsize (b1 {suc zero} {zero} (λ _ → b0)) ≡ suc zero
bsize-it = refl

-- The same two among the arguments of ONE data constructor of one index
data T2 (A : Set) : Set where
  mk : A → A → T2 A

data QC (p : ℕ) : T2 ℕ → Set where
  c0 : QC p (mk p zero)
  c1 : {n : ℕ} → (ℕ → QC p (mk p n)) → QC p (mk p (plus n n))

csize : {i : T2 ℕ} → QC (suc zero) i → ℕ
csize c0     = zero
csize (c1 h) = suc (csize (h zero))

csize-it : csize (c1 {suc zero} {zero} (λ _ → c0)) ≡ suc zero
csize-it = refl
