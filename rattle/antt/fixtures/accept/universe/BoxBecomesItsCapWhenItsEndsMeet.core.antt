-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- box r s A [ψ ↦ (z. B) u] a is a at r = s (docs/kernel/universe.md "Formal composite types"),
-- also when r = s comes to hold by restricting a box built earlier (docs/soundness-ledger.md,
-- stability under restriction). The box is built at a generic j. Under j = 0 its type is the cap
-- type Bool and it must be its cap.

data Bool : Type 0 where
  true : Bool
  false : Bool

capAtTheStart : (a : Bool) (i j : 𝕀) → Sub (hcom 0 j (Type 0) [i = 0 ↦ k. Bool] Bool) [j = 0 ↦ a]
capAtTheStart = λ a (i j : 𝕀). let v : hcom 0 j (Type 0) [i = 0 ↦ k. Bool] Bool = box 0 j Bool [i = 0 ↦ (k. Bool) a] a in in_s v
