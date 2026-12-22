-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
-- A term variable bound BEFORE a level of the same name: Agda lets the later binder shadow the
-- earlier ('(j : ℕ) {j : Level}'). antt
-- writes every level parameter in front of the binders ('f {j} : (j : Nat) → …') and lets no
-- term variable be spelled like a level parameter in scope ('Scope: `j` is a level parameter
-- here'). So a term variable keeps off every level parameter
-- of its signature: the binder ('f'), the clause's own name for it ('g2'), and a binder inside
-- an earlier binder's type ('f5').
module Slip.LevelName where

open import Cubical.Foundations.Prelude
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

f : (j : ℕ) {j : Level} (A : Type j) → A → A
f _ A a = a

use : ℕ
use = f zero ℕ (suc zero)

use-it : use ≡ suc zero
use-it = refl

-- the term variable is used after the level is bound: the clause names it too
g : (j : ℕ) {j : Level} (A : Type j) → A → ℕ
g n A a = n

-- the CLAUSE names the variable j; the signature does not
g2 : (n : ℕ) {j : Level} (A : Type j) → A → ℕ
g2 j A a = j

use-g2 : g2 (suc zero) ℕ zero ≡ suc zero
use-g2 = refl

-- a binder inside an earlier binder's type, used in its codomain
data Fin : ℕ → Type where
  fzero : {n : ℕ} → Fin (suc n)

f5 : (A : (j : ℕ) → Fin j → Type) {j : Level} (B : Type j) → B → B
f5 A B b = b
