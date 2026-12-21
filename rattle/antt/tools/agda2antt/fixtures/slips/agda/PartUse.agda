-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module PartUse where

open import Base
import PartName

-- antt reads a bare 'then' beside 'if_then_else_' as the operator's name part ("`then` is a name
-- part of `if_then_else_` and cannot stand here"), so an imported name spelled like one is
-- written qualified, as the Agda source has it here: 'PartName.then', and a data constructor in a
-- pattern too: 'PartName.else'
if_then_else_ : Bool → ℕ → ℕ → ℕ
if true then x else y = x
if false then x else y = y

e : ℕ
e = PartName.then (if true then zero else suc zero)

e-it : e ≡ suc zero
e-it = refl

pick : PartName.D → ℕ
pick PartName.else  = zero
pick PartName.other = suc zero

pick-it : pick PartName.else ≡ zero
pick-it = refl

pick-it′ : pick PartName.other ≡ suc zero
pick-it′ = refl
