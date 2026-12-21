-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- PAIRS OF SPELLINGS, all admitted: reject/clauses/WhetherAnIndexIsAVariableIsAskedUpToConversion with its refused groups written by their remedies
-- (§12.4). An index spelled `(p.0 , p.1)` converts with a variable; each group states one function at types
-- that convert, and gets one verdict (matches §1.3, Law 1).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

record Sg : Type 0 where
  fst : ℕ
  snd : ℕ

-- A flat `elim` expression is placed as the eliminator where the indices are variables. By equations `suc a = p.0` would be stuck.
data A : ℕ × ℕ → Type 0 where
  ca : (a b : ℕ) → A (suc a, b)

mod _ (p : ℕ × ℕ) where
  flat-var : A p → ℕ
  flat-var v = elim v as (λ _ _. ℕ) [ ca a b ↦ zero ]

  flat-pair : A (p.0, p.1) → ℕ  -- was refused
  flat-pair v = elim v as (λ _ _. ℕ) [ ca a b ↦ zero ]

-- A constructor whose own index is a declared record's value, which rule 2 cannot give the variable: the match goes by equations, in an `elim` expression too
data E : Sg → Type 0 where
  ce : (a b : ℕ) → Fin zero → E (record { fst = a; snd = b })
  de : {u : Sg} → ℕ → E u

mod _ (q : Sg) where
  target-var : E q → ℕ  -- was refused
  target-var v = elim v [ de n ↦ n | ce a b f ↦ elim f [ ] ]

  target-spelled : E (record { fst = q.fst; snd = q.snd }) → ℕ
  target-spelled v = elim v [ de n ↦ n | ce a b f ↦ elim f [ ] ]

-- A named induction hypothesis is the expression at the field only where the indices are variables
data L : ℕ × ℕ → Type 0 where
  l0 : {u : ℕ × ℕ} → L u
  l1 : {u : ℕ × ℕ} → L (u.1, u.0) → L u

hypothesis-var : (p : ℕ × ℕ) → L p → ℕ
hypothesis-var p v = elim v as (λ _ _. ℕ) [ l0 ↦ zero | l1 (x → h) ↦ suc h ]

hypothesis-pair : (p : ℕ × ℕ) → L (p.0, p.1) → ℕ  -- was refused
hypothesis-pair p v = elim v as (λ _ _. ℕ) [ l0 ↦ zero | l1 (x → h) ↦ suc h ]

local-hypothesis-var : (p : ℕ × ℕ) → L p → ℕ
local-hypothesis-var p v = elim v as (λ _ _. ℕ) [ l0 ↦ zero | l1 (x → h) ↦ suc h ]

local-hypothesis-pair : (p : ℕ × ℕ) → L (p.0, p.1) → ℕ  -- was refused
local-hypothesis-pair p v = elim v as (λ _ _. ℕ) [ l0 ↦ zero | l1 (x → h) ↦ suc h ]

-- An equation that is SOLVED at either spelling is solved alike: `p ≔ (a , b)`, which leaves `a` a variable for the nested pattern, and not `a ≔ p.0`
data W : ℕ × ℕ → ℕ → Type 0 where
  w : (a b : ℕ) → W (a, b) zero

solved-var : (p : ℕ × ℕ) → W p zero → ℕ
solved-var p (w zero b) = b
solved-var p (w (suc a) b) = a

solved-pair : (p : ℕ × ℕ) → W (p.0, p.1) zero → ℕ  -- was refused
solved-pair p (w zero b) = b
solved-pair p (w (suc a) b) = a

-- Two matches in one declaration, of which the first wants rule 2 and the second equations: each goes by its own indices
mod _ (p : ℕ × ℕ) (q : Sg) where
  two-var-var : A p → E q → ℕ  -- was refused
  two-var-var u v = elim u as (λ _ _. ℕ) [ ca a b ↦ elim v [ de n ↦ n | ce a b f ↦ elim f [ ] ] ]

  two-pair-var : A (p.0, p.1) → E q → ℕ  -- was refused
  two-pair-var u v = elim u as (λ _ _. ℕ) [ ca a b ↦ elim v [ de n ↦ n | ce a b f ↦ elim f [ ] ] ]

  two-var-spelled : A p → E (record { fst = q.fst; snd = q.snd }) → ℕ
  two-var-spelled u v = elim u as (λ _ _. ℕ) [ ca a b ↦ elim v [ de n ↦ n | ce a b f ↦ elim f [ ] ] ]

  two-pair-spelled : A (p.0, p.1) → E (record { fst = q.fst; snd = q.snd }) → ℕ  -- was refused
  two-pair-spelled u v = elim u as (λ _ _. ℕ) [ ca a b ↦ elim v [ de n ↦ n | ce a b f ↦ elim f [ ] ] ]

-- A variable of the matched type's parameters that the solution step may not take, because a course-of-values memo bound since mentions it: the equation is taken by fields
data K (u : ℕ × ℕ) : Type 0 where
  kn : K u
  kc : K u → K u

data Eq2 (a : ℕ × ℕ) : ℕ × ℕ → Type 0 where
  rf : Eq2 a a

held-var : (p : ℕ × ℕ) (x y : ℕ) → K p → Eq2 p (x, y) → ℕ  -- was refused
held-var p x y kn rf = x
held-var p x y (kc kn) rf = x
held-var p x y (kc (kc r)) rf = held-var p x y r rf

held-pair : (p : ℕ × ℕ) (x y : ℕ) → K p → Eq2 (p.0, p.1) (x, y) → ℕ
held-pair p x y kn rf = x
held-pair p x y (kc kn) rf = x
held-pair p x y (kc (kc r)) rf = held-pair p x y r rf

-- The second attempt at the equations is wanted for `q`, which is fixed. `g`, of the parameters, is solved in it as in the first, `g ≔ (a , b)`, so that `suc n = g.0` computes
data Z (g : ℕ × ℕ) : ℕ × ℕ → ℕ × ℕ → ℕ → Type 0 where
  zc : (c d : ℕ) → Z g g (c, d) g.0

mod _ (q : ℕ × ℕ) where
  taken : (n : ℕ) (g : ℕ × ℕ) (a b : ℕ) → Z g (a, b) q (suc n) → ℕ
  taken n g a b (zc c d) = c

-- A flat `elim` is the eliminator whatever the constructors' own indices are
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

data G : ℕ → Type 0 where
  g0 : (n : ℕ) → G (dbl n)

computed-index : (n : ℕ) → G n → ℕ
computed-index n v = elim v as (λ _ _. ℕ) [ g0 m ↦ zero ]

-- A constructor's own index that is a parameter. Spelled `(u.0 , u.1)`, `λ x. f x` or `λ i. q i`, the parameter converts with a variable, which rule 2 gives the index variable
data Eq (A : Type 0) (a : A) : A → Type 0 where
  same : Eq A a a
  step : (b : A) → Eq A a b → Eq A a b

parameter-var : (u v : ℕ × ℕ) → Eq (ℕ × ℕ) u v → ℕ
parameter-var u v e0 = elim e0 as (λ _ _. ℕ) [ same ↦ zero | step b (t → h) ↦ suc h ]

parameter-pair : (u v : ℕ × ℕ) → Eq (ℕ × ℕ) (u.0, u.1) v → ℕ  -- was refused
parameter-pair u v e0 = elim e0 as (λ _ _. ℕ) [ same ↦ zero | step b (t → h) ↦ suc h ]

parameter-function : (f g : ℕ → ℕ) → Eq (ℕ → ℕ) f g → ℕ
parameter-function f g e0 = elim e0 as (λ _ _. ℕ) [ same ↦ zero | step b t ↦ zero ]

parameter-lambda : (f g : ℕ → ℕ) → Eq (ℕ → ℕ) (λ x. f x) g → ℕ  -- was refused
parameter-lambda f g e0 = elim e0 as (λ _ _. ℕ) [ same ↦ zero | step b t ↦ zero ]

abbrev Loop : ℕ → Type 0
Loop a = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ a ]

parameter-path : (a : ℕ) (q r : Loop a) → Eq (Loop a) (λ i. q i) r → ℕ  -- was refused
parameter-path a q r e0 = elim e0 as (λ _ _. ℕ) [ same ↦ zero | step b t ↦ zero ]

-- A constructor's own index spelled over one of its own fields is left as the declaration spells it. The match goes by equations, which leave the context as it is, so the case may
-- hand back `h`
data Mk : ℕ × ℕ → Type 0 where
  mk : (p : ℕ × ℕ) → Fin p.0 → Mk (p.0, p.1)

over-a-field : (q : ℕ × ℕ) (h : Fin q.0) → Mk q → Fin q.0
over-a-field q h = elim [ mk p f ↦ h ]

-- An index spelled through an abbreviation that unfolds to a variable is that variable. By equations the field `b` would be `x.0`, which is no variable: the inner `elim` would get a
-- constant motive at it, and the one on `xs` an index that is stuck
data Vec : ℕ → Type 0 where
  nil : Vec zero
  cons : (n : ℕ) → ℕ → Vec n → Vec (suc n)

data Wd : ℕ × ℕ → Type 0 where
  wd : (b c : ℕ) → Vec b → Wd (b, c)

abbrev same-pair : ℕ × ℕ → ℕ × ℕ
same-pair p = p

data Holds : ℕ → Type 0 where
  holds : (n : ℕ) → Holds n

abbreviated-var : (x : ℕ × ℕ) → Wd x → Holds x.0
abbreviated-var x v = elim v [ wd b c xs ↦ elim b as (λ j. Holds j) [ zero ↦ holds zero | suc k ↦ holds (suc k) ] ]

abbreviated : (x : ℕ × ℕ) → Wd (same-pair x) → Holds x.0  -- was refused
abbreviated x v = elim v [ wd b c xs ↦ elim b as (λ j. Holds j) [ zero ↦ holds zero | suc k ↦ holds (suc k) ] ]

abbreviated-inner-var : (x : ℕ × ℕ) → Wd x → ℕ
abbreviated-inner-var x v = elim v [ wd b c xs ↦ elim xs as (λ _ _. ℕ) [ nil ↦ zero | cons n a t ↦ a ] ]

abbreviated-inner : (x : ℕ × ℕ) → Wd (same-pair x) → ℕ  -- was refused
abbreviated-inner x v = elim v [ wd b c xs ↦ elim xs as (λ _ _. ℕ) [ nil ↦ zero | cons n a t ↦ a ] ]

-- A function by clauses binds `x` and `h` again, so its case may use `h` at the field. An `elim` expression may not, at any spelling:
-- accept/clauses/ElimCaseUsesAHypothesisAtAFieldOfAnAbbreviatedIndex.antt
needs : (n : ℕ) → Holds n → ℕ
needs n q = n

leans-by-clauses : (x : ℕ × ℕ) (h : Holds x.0) → Wd (same-pair x) → ℕ
leans-by-clauses x h (wd b c xs) = needs b h
