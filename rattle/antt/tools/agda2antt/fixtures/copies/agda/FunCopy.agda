-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A FUNCTION copied by a module application. 'Sem' has a hidden parameter okS and 'User', which
-- opens it through 'Defs', has an okS of its own, so the converter writes the hidden one explicit
-- in 'User''s copies of 'semOf' and 'twice', and then writes those clauses out (src/eta.rs).
module FunCopy where
open import Base

record Str (okS : ℕ → Set) : Set where
  constructor str
  field pt : okS zero
open Str

module Orig (N : Set) where
  module Sem {okS : ℕ → Set} (M : Str okS) where
    semOf : ℕ → okS zero
    semOf _ = pt M

    twice : ℕ → okS zero
    twice n = semOf (suc n)

module Defs (N : Set) where
  open Orig N public

  admOf : ℕ → ℕ
  admOf n = suc n

module User (N : Set) (okS : ℕ → Set) (M : Str okS) where
  open Defs N

  use : ℕ → okS zero
  use n = Sem.semOf M n

  module S2 = Sem

  use2 : {okS′ : ℕ → Set} → Str okS′ → ℕ → okS′ zero
  use2 M′ n = S2.twice M′ (admOf n)

Const : ℕ → Set
Const _ = ℕ

five seven : ℕ
five  = suc (suc (suc (suc (suc zero))))
seven = suc (suc five)

module I = User Bool Const (str five)

-- the applying module's own structure
use-it : I.use zero ≡ five
use-it = refl

-- another structure, given where the copy's hidden okS stands
use2-it : I.use2 {okS′ = Const} (str seven) zero ≡ seven
use2-it = refl

-- a copy called directly: the instance holds 'str five', the call passes 'str seven'
copy-it : I.S2.twice {okS = Const} (str seven) five ≡ seven
copy-it = refl
