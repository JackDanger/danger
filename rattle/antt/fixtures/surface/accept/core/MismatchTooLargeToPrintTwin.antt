-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The honest twin of reject/core/MismatchTooLargeToPrint.antt: the index is right, so no message is made and the two types are not read back.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev dup : {A : Type 0} → A → A × A
dup x = (x , x)

data Tk (n : ℕ) {Y : Type 0} (y : Y) : Type 0 where
  tk : Tk n y

abbrev mk0 : {Y : Type 0} (y : Y) → Tk zero y
mk0 y = tk

abbrev f : ℕ → ℕ
f a = let x0 = dup a in let x1 = dup x0 in let x2 = dup x1 in let x3 = dup x2 in let x4 = dup x3 in let x5 = dup x4 in let x6 = dup x5 in let x7 = dup x6 in let x8 = dup x7 in let x9 = dup x8 in let x10 = dup x9 in let x11 = dup x10 in let x12 = dup x11 in let x13 = dup x12 in let x14 = dup x13 in let x15 = dup x14 in let x16 = dup x15 in let x17 = dup x16 in let x18 = dup x17 in let x19 = dup x18 in let x20 = dup x19 in let u : Tk zero x20 = mk0 x20 in zero
