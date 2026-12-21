-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- reject/clauses/ACaseIsRefutedPastAnEquationStuckOnARigidVariable by its remedy (matches §7.0): the index at which the left-out case
-- clashes is declared FIRST in the family, so the clash is met before any equation that is stuck. `cycle` is written by clauses, where `a` is the
-- function's own argument (§7.4).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data ⊥ : Type 0 where
data T : ℕ → ℕ → ℕ → Type 0 where
  both : {m n k : ℕ} → T (suc k) (suc m) (suc n)
  last : {m n : ℕ} → T zero m n
data E : ℕ → ℕ → Type 0 where
  one : {m : ℕ} → E (suc m) zero

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ _. x

abbrev expression : (a b : ℕ) → T zero a b → ℕ
expression a b v = elim v [ last ↦ suc zero ]

abbrev expression-computes : expression zero (suc zero) last ≡ suc zero
expression-computes = refl

-- the goal names the scrutinee, and the variable twice
abbrev R : (a : ℕ) → T zero a a → Type 0
R a v = ℕ
abbrev dependent : (a : ℕ) (v : T zero a a) → R a v
dependent a v = elim v [ last ↦ zero ]

-- the goal names an entry of the context whose type depends on the variable
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
abbrev keeps : (a b : ℕ) → Vec ℕ a → T zero a b → Vec ℕ a
keeps a b w v = elim v [ last ↦ w ]

-- by clauses, the variables bound outside the function
abbrev inAWhere : (a b : ℕ) → T zero a b → ℕ
inAWhere a b v = go v
  where
    go : T zero a b → ℕ
    go last = zero
mod _ (a b : ℕ) where
  abbrev inAModule : T zero a b → ℕ
  inAModule last = zero

-- past the stuck equation a variable of the function's own is solved, and the goal names the scrutinee
mod _ (a : ℕ) where
  abbrev ownIndexToo : (b : ℕ) (v : T zero a b) → v ≡ v
  ownIndexToo b last = refl

-- a cycle in place of a clash: `a = suc m`, then `a = m`
data C : ℕ → ℕ → Type 0 where
  cy : {m : ℕ} → C (suc m) m
  ok : {n m : ℕ} → C n m
abbrev cycle : (a : ℕ) → C a a → ℕ
cycle a ok = zero

-- no case at all
abbrev none : (a : ℕ) → E a (suc zero) → ⊥
none a v = elim v [ ]
