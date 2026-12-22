-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A data type's PARAMETER that is not the same wherever the type occurs in its constructors' types:
-- 'all : (σ : S) → Fm Δ (σ ∷ Γ) → Fm Δ Γ' has Fm at 'σ ∷ Γ'. Agda allows that in a constructor's
-- arguments. antt allows it nowhere ('NotASignature: … what varies between constructors is an
-- INDEX'). That parameter and all after it
-- are printed as indices: 'data Lang-Fm (S : Type 0) (Δ : Lang-Ctx S) : (Γ : Lang-Ctx S) → Type 0',
-- and each constructor binds '{Γ : Lang-Ctx S}'. A use of a constructor has nothing written there.
module VariedParameter where

open import Base

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infixr 5 _∷_

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

data Both (A B : Set) : Set where
  both : A → B → Both A B

-- in a section: the section's parameter comes first and stays a parameter
module Lang (S : Set) where

  Ctx : Set
  Ctx = List S

  -- Δ stays a parameter, Γ varies
  data Fm (Δ : Ctx) (Γ : Ctx) : Set where
    var  : ∀ {σ} → σ ∈ Γ → Fm Δ Γ
    rel  : ∀ {σ} → σ ∈ Δ → Fm Δ Γ
    _∧_  : Fm Δ Γ → Fm Δ Γ → Fm Δ Γ
    all  : (σ : S) → Fm Δ (σ ∷ Γ) → Fm Δ Γ

  -- its one parameter varies, and a field has another type of the kind at a closed context
  data Sch (Δ : Ctx) : Set where
    fo   : Fm Δ [] → Sch Δ
    all² : (π : S) → Sch (π ∷ Δ) → Sch Δ

  Idx : Ctx → Set
  Idx Γ = ∀ {σ} → σ ∈ Γ → ℕ

  none : Idx []
  none ()

  under : ∀ {Γ τ} → Idx Γ → Idx (τ ∷ Γ)
  under ι here      = zero
  under ι (there v) = suc (ι v)

  up : ∀ {Γ} → Idx Γ → Idx Γ
  up ι v = suc (ι v)

  -- hidden contexts; the arguments typed by them stand BEFORE the formula; the call changes them
  enc : ∀ {Δ Γ} → Idx Γ → Idx Δ → Fm Δ Γ → ℕ
  enc ι κ (var v)   = ι v
  enc ι κ (rel v)   = suc (suc (suc (κ v)))
  enc ι κ (φ ∧ ψ)   = plus (enc ι κ φ) (enc ι κ ψ)
  enc ι κ (all σ φ) = enc (under ι) (up κ) φ

  encS : ∀ {Δ} → Idx Δ → Sch Δ → ℕ
  encS κ (fo φ)     = enc none κ φ
  encS κ (all² π s) = encS (under κ) s

-- the formula FIRST, the argument typed by its context after it; the result a type; a call under a binder
module Truth (S : Set) (El : S → Set) where
  open Lang S

  Env : Ctx → Set
  Env Γ = ∀ {σ} → σ ∈ Γ → El σ

  ε : Env []
  ε ()

  _▸_ : ∀ {Γ τ} → Env Γ → El τ → Env (τ ∷ Γ)
  (γ ▸ x) here      = x
  (γ ▸ x) (there v) = γ v

  Tr : ∀ {Δ Γ} → Fm Δ Γ → Env Γ → Set
  Tr (var v)   γ = γ v ≡ γ v
  Tr (rel v)   γ = ℕ
  Tr (φ ∧ ψ)   γ = Both (Tr φ γ) (Tr ψ γ)
  Tr (all σ φ) γ = (x : El σ) → Tr φ (γ ▸ x)

-- the parameter that varies is NOT the last: the one after it becomes an index with it
data Mid (xs : List ℕ) (n : ℕ) : Set where
  stop : Mid xs n
  more : Mid (n ∷ xs) n → Mid xs n

len : List ℕ → ℕ
len []       = zero
len (x ∷ xs) = suc (len xs)

mid : ∀ {xs n} → Mid xs n → ℕ
mid {xs} {n} stop = plus n (len xs)
mid (more m)      = mid m

-- the parameter that varies is HIDDEN: antt has no hidden index, so it is written at every use of the type
data Hid {xs : List ℕ} : Set where
  hstop : Hid
  hmore : (k : ℕ) → Hid {k ∷ xs} → Hid {xs}

hid : ∀ {xs} → Hid {xs} → ℕ
hid {xs} hstop = len xs
hid (hmore k h) = hid h

-- a function that calls itself through a function-valued field at another parameter: it is printed by
-- clauses, as over any indexed type, not as one 'elim', whose motive binds no index
data Bd (x : ℕ) : Set where
  b0 : Bd x
  bf : (ℕ → Bd (suc x)) → Bd x
  bg : ((k : ℕ) → Bd (plus k x)) → Bd x

bd : ∀ {x} → Bd x → ℕ
bd {x} b0 = x
bd (bf f) = bd (f zero)
bd (bg f) = bd (f (suc (suc zero)))

-- a control: both parameters are the same everywhere, and stay parameters
data Uni (xs : List ℕ) (n : ℕ) : Set where
  ustop : Uni xs n
  umore : Uni xs n → Uni xs n

open Lang Bool
open Truth Bool (λ _ → ℕ)

e-enc : enc {[]} {[]} none none (all true (all false (var (there here) ∧ var here))) ≡ suc zero
e-enc = refl
e-encS : encS {[]} none (all² true (all² false (fo (all true (rel (there here) ∧ var here))))) ≡ suc (suc (suc (suc (suc zero))))
e-encS = refl
e-tr : Tr {[]} {[]} (all true (all false (var (there here) ∧ var here))) ε
e-tr = λ x y → both refl refl
e-mid : mid {[]} {suc zero} (more (more stop)) ≡ suc (suc (suc zero))
e-mid = refl
e-hid : hid {[]} (hmore zero (hmore zero (hmore zero hstop))) ≡ suc (suc (suc zero))
e-hid = refl
e-bd : bd {zero} (bf (λ _ → bg (λ _ → b0))) ≡ suc (suc (suc zero))
e-bd = refl
