-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Six indices, each a pair: six index equations, which η splits into twelve. No index's type depends on another index, so no index equation is transported:
-- only the matched value's own is (matches §7). If every later equation were transported along every earlier one, `f` would meet the step limit.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data M : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Type 0 where
  mz : (a b c d e g : ℕ) → M (a, zero) (b, zero) (c, zero) (d, zero) (e, zero) (g, zero)
  ms : (a a' b b' c c' d d' e e' g g' : ℕ) → M (suc a, suc a') (suc b, suc b') (suc c, suc c') (suc d, suc d') (suc e, suc e') (suc g, suc g')

abbrev f : (a a' b b' c c' d d' e e' g g' : ℕ) → M (suc a, suc a') (suc b, suc b') (suc c, suc c') (suc d, suc d') (suc e, suc e') (suc g, suc g') → ℕ
f a a' b b' c c' d d' e e' g g' (ms x _ _ _ _ _ _ _ _ _ _ _) = x

test : Id ℕ (f zero zero zero zero zero zero zero zero zero zero zero zero (ms zero zero zero zero zero zero zero zero zero zero zero zero)) zero
test = refl
