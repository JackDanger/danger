-- expect: accept
-- nf: six
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §1.5 verbatim, nominal records: `Monoid` with a fixity declared among
-- its fields (in force for the later fields, inside the body), `ℕ+Monoid` by a record literal whose
-- operator field is given the section-free name ◌+◌, and `mconcat` projecting `M.ε` and the
-- operator `M.◌·◌` used prefix (docs/elaborator/s4 §4.6; records nominal: `data`
-- recursive, `record` not), then `msquare` in a `mod _` over M with `open M use …`:
-- the opened operator infix, ε renamed. First, in the page's words, what it uses from
-- §1.1, §1.2 and §1.6 (List's fixity line without ◌++◌, which this file does not define) and
-- the `+-assoc` the page assumes "proved like +-comm".
--   The pinned normal form folds one, two, three with ◌+◌ from ε = zero.
abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = PathP (λ _. A) a b         -- an implicit given by name; a path constructor's  base ≡ base
                                             --   is literally (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ i. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)            -- clauses are sugar for elim (§2.3); the call  m + n  is m's hypothesis at n

abbrev +-idr : (m : ℕ) → m + zero ≡ m
+-idr = elim [ zero ↦ refl | suc (m → h) ↦ ap suc h ]      -- (m → h) names the induction hypothesis h

abbrev +-assoc : (m n k : ℕ) → (m + n) + k ≡ m + (n + k)
+-assoc = elim [ zero ↦ λ n k. refl | suc (m → h) ↦ λ n k. ap suc (h n k) ]

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where       -- {ℓ}: level parameters, right after the name (§2.2)
  []  : List A
  ◌∷◌ : A → List A → List A

pub record Monoid {ℓ} (A : Type ℓ) : Type ℓ where    -- nominal; fields directly under where; non-recursive (ruled)
  infixl 7 ◌·◌                                  -- a fixity among the fields, in force for the later fields (and for names an `open` brings in)
  pub ε     : A
  pub ◌·◌   : A → A → A
  pub assoc : (x y z : A) → (x · y) · z ≡ x · (y · z)
  pub idl   : (x : A) → ε · x ≡ x
  pub idr   : (x : A) → x · ε ≡ x

abbrev ℕ+Monoid : Monoid ℕ
ℕ+Monoid = record { ε = zero ; ◌·◌ = ◌+◌ ; assoc = +-assoc ; idl = λ x. refl ; idr = +-idr }

abbrev mconcat {ℓ} : {A : Type ℓ} → Monoid A → List A → A
mconcat M = elim [ [] ↦ M.ε | x ∷ (xs → r) ↦ M.◌·◌ x r ]   -- the projection  M.ε ; a projected
                                                               --   operator is used prefix (no  x M.· r)

mod _ {ℓ} {A : Type ℓ} (M : Monoid A) where  -- open: the listed fields of the VALUE M as names of this
  open M use ◌·◌, ε as unit  --   block — ◌·◌ infixl 7 as the record body declared, ε renamed —, each use

  abbrev msquare : A → A  --   the projection from M:  x · x · unit  is exactly
  msquare x = x · x · unit  --   M.◌·◌ (M.◌·◌ x x) M.ε; the list is mandatory (no glob)

abbrev six : ℕ
six = mconcat ℕ+Monoid (suc zero ∷ suc (suc zero) ∷ suc (suc (suc zero)) ∷ [])
