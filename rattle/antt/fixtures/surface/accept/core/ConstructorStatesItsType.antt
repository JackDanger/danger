-- expect: accept
-- nf: total
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A constructor of ONE admitted data type that has parameters (or indices, or levels), applied
-- to its fields where NO type is expected — under an unannotated `let`, as an `elim` scrutinee —
-- states its own type: its data type at a fresh metavariable per level, parameter and index,
-- as a function head states its declared type with a metavariable per omitted implicit
-- (docs/elaborator/s4 §4.5: it makes constructors act the
-- same as functions). Its fields decide the parameters they mention (`some (suc zero) : Opt ℕ`); a
-- later use decides the rest (`inl (suc zero)`'s `B` and level, by `fromSum e`). A BARE one
-- states the Π over its fields (`let f = inr in …` : `?B → ?A ⊎ ?B`); one applied to SOME of
-- its fields is a function head — that Π's η-expansion, applied to what is written, exactly as
-- a function of its fields (`let g = pair true in …` : `?B → Pair Bool ?B`). The
-- kernel's constructor term is unchanged — it stores the fields only. A parameter nothing
-- decides is reported (reject/core/ConstructorStatesUndeterminedType,
-- ConstructorPartialUndetermined).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

data Opt (A : Type 0) : Type 0 where
  none : Opt A
  some : A → Opt A

data Bool : Type 0 where
  true false : Bool

infixr 1 ◌⊎◌
data ◌⊎◌ {ℓ} (A B : Type ℓ) : Type ℓ where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

abbrev getOr : Opt ℕ → ℕ
getOr none = zero
getOr (some n) = n

abbrev fromSum : ℕ ⊎ Bool → ℕ
fromSum (inl n) = n
fromSum (inr _) = zero

abbrev s1 : ℕ
s1 = let p = some (suc zero) in getOr p

abbrev s2 : ℕ
s2 = elim (some zero) [ none ↦ zero | some k ↦ suc k ]

abbrev s3 : ℕ
s3 = let e = inl (suc zero) in fromSum e

-- a level-polymorphic type whose only parameter (and so its level) the FIELD decides, with no
-- later use of the type: `wrap (suc zero) : Wrap {0} ℕ`
data Wrap {ℓ} (A : Type ℓ) : Type ℓ where
  wrap : A → Wrap A

abbrev s4 : ℕ
s4 = elim (wrap (suc zero)) [ wrap k ↦ k ]

-- (the decision's own example: a BARE constructor passed where a function of undetermined
-- type is expected — `apply inl zero`, `inl ⇐ ?A → ?B` — is completed by that Π's binder and
-- refines its result type, since "refine constructors")
abbrev apply : {A B : Type 0} → (A → B) → A → B
apply f a = f a

abbrev s5 : ℕ
s5 = fromSum (apply inl (suc zero))

-- a BARE constructor with no type expected at all states its Π: `f : ?B → ?A ⊎ ?B`, decided by
-- the later `fromSum (f true)`; `g : ?A → ?B → Pair ?A ?B` by `second (g true (suc zero))`
abbrev s6 : ℕ
s6 = let f = inr in fromSum (f true)

data Pair (A B : Type 0) : Type 0 where
  pair : A → B → Pair A B

abbrev second : Pair Bool ℕ → ℕ
second (pair _ n) = n

abbrev s7 : ℕ
s7 = let g = pair in second (g true (suc zero))

-- (a plain one too: `suc` bare states `ℕ → ℕ`)
abbrev s8 : ℕ
s8 = let f = suc in f zero

-- applied to SOME of its fields: a function head — `pair true : ?B → Pair Bool ?B`, `B` decided
-- by the later `second (g (suc zero))`, as `pair`'s own partial application would be
abbrev s9 : ℕ
s9 = let g = pair true in second (g (suc zero))

-- … through a DEPENDENT telescope with a leading implicit field: `vcons zero : Vec ?A ?n →
-- Vec ?A (suc ?n)` with `A ≔ ℕ` from the written head and `n ≔ zero` from the later `vnil`
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev vlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vlen vnil = zero
vlen (vcons _ xs) = suc (vlen xs)

abbrev s10 : ℕ
s10 = let h = vcons zero in vlen (h vnil)

-- … with the implicit field written by name, as at a function's application
abbrev s11 : ℕ
s11 = let h = vcons {n = zero} (suc zero) in vlen (h vnil)

-- … and with an implicit field AFTER an explicit one: applied to the explicit field before it,
-- the head's skeleton inserts the implicit where it stands (`mk zero : Vec ℕ ?n → W ℕ ?n`, `n`
-- from the later `vcons`); BARE, `mk` states the plain Π `(x : ?A) → (n : ℕ) → Vec ?A n → W ?A n`
-- — a `let`-bound value has no implicit skeleton, as for a function of that signature, so
-- every binder of `f` is then written
data W (A : Type 0) : ℕ → Type 0 where
  mk : (x : A) → {n : ℕ} → Vec A n → W A n

abbrev wlen : {A : Type 0} {n : ℕ} → W A n → ℕ
wlen (mk _ v) = vlen v

abbrev s12 : ℕ
s12 = let f = mk zero in wlen (f (vcons zero vnil))

abbrev s12b : ℕ
s12b = let f = mk in wlen (f zero (suc zero) (vcons zero vnil))

-- … and as an ARGUMENT whose type is not yet determined (`keep`'s `T`): it states its function
-- type there too and the two are unified, as a function's partial application would be
abbrev keep : {T : Type 0} → T → T
keep t = t

abbrev s13 : ℕ
s13 = second (keep (pair true) (suc (suc zero)))

-- … also beneath the binders of an expected FUNCTION type that ends undetermined (`apply`'s
-- `A → B`): when the constructor does not fit the peeled binder exactly — bare `pair` (two
-- fields, one binder) or `triple true` (still one field short after the binder) — it states
-- its type and the mode switch compares the two, as for a function's partial application;
-- fitting exactly (`apply (pair true) n`, one field + one binder — as s5's `apply inl n`) it
-- refines the type as before
abbrev s14 : ℕ
s14 = second (apply pair true (suc zero))

data Triple (A B C : Type 0) : Type 0 where
  triple : A → B → C → Triple A B C

abbrev third : Triple Bool ℕ Bool → ℕ
third (triple _ n _) = n

abbrev s15 : ℕ
s15 = third (apply (triple true) (suc zero) false)

abbrev s15b : ℕ
s15b = let r = apply (triple true) (suc zero) in third (r false)

abbrev total : ℕ
total = s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s12b + s13 + s14 + s15 + s15b
