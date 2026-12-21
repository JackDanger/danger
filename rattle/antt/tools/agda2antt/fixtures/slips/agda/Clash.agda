-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Clauses that match mk or hold, whose hidden field Agda names the variable for after the
-- field's binder (item), where the constructor item is in scope: the variable must not be
-- printed under the constructor's name.
module Clash where

open import Base
open import Tagged
open import Shelf

weigh : Tagged → Shelf → ℕ
weigh (mk b) (item n) = n
weigh (mk b) empty    = zero

hidden : Tagged → Shelf → ℕ
hidden (mk {k} b) (item n) = k
hidden (mk {k} b) empty    = k

-- the field stays hidden: the variable is printed beside its label
held : Holder → Shelf → ℕ
held (hold s) (item n) = n
held (hold s) empty    = zero

-- no clause names item: the converter prints the catch-all clause once for each constructor
catch : Tagged → Shelf → ℕ
catch (mk b) empty = zero
catch (mk b) s     = suc zero

-- variables called like constructors of antt's built-in module
pick : ℕ → ℕ → Bool → ℕ
pick yes no true  = yes
pick yes no false = no

weigh-it : weigh (mk {suc zero} true) (item zero) ≡ zero
weigh-it = refl

hidden-it : hidden (mk {suc zero} true) (item zero) ≡ suc zero
hidden-it = refl

held-it : held (hold (same (suc zero))) (item zero) ≡ zero
held-it = refl

catch-it : catch (mk {zero} true) (item zero) ≡ suc zero
catch-it = refl

pick-it : pick zero (suc zero) false ≡ suc zero
pick-it = refl
