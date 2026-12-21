-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Named modules that the file needs, and that need the file.
module Below where

open import Base

data Coin : Set where
  penny pound : Coin

unit : ℕ
unit = one

Purse : ℕ
Purse = three

module Purse where
  worth : Coin → ℕ
  worth penny = unit
  worth pound = plus unit two

  P : ℕ
  P = worth pound

  under : let Q = P in {P : ℕ} → P ≡ Q → ℕ
  under {P} _ = suc P

record Pair : Set where
  constructor pair
  field
    fst snd : ℕ

  sum : ℕ
  sum = plus fst (plus snd snd)

  swap : Pair
  swap = record { fst = snd ; snd = fst }

  rich : ℕ
  rich = plus sum Purse.P

flip : Coin → Coin
flip penny = pound
flip pound = penny

label : let u = unit in {Purse unit : ℕ} → Purse ≡ Purse.P → unit ≡ u → ℕ
label {Purse} {unit} _ _ = plus Purse unit

rich-is : Pair.rich (Pair.swap (pair one zero)) ≡ plus two three
rich-is = refl

label-is : label refl refl ≡ plus (Purse.worth (flip pound)) Purse
label-is = refl

under-is : Purse.under refl ≡ suc three
under-is = refl
