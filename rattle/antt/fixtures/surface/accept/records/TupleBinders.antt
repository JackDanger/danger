-- expect: accept
-- nf: total
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Tuple patterns in λ and `let` (docs/surface-syntax.md §1.7 "swap = λ (a , b). (b , a)";
-- docs/elaborator/s4 §4.2/§4.4 as built: an irrefutable tuple pattern in a binder desugars to
-- projections — `λ (x , y). e` is `λ p. let x = p.0 in let y = p.1 in e`, and
-- `let (x , y) = v in e` likewise; no matching is involved): the names are in scope with their
-- VALUES, so a component's type may depend on an earlier one; patterns nest; `_` skips one.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev swap : {A B : Type 0} → A × B → B × A
swap = λ (a , b). (b , a)

-- three components (a flat ternary Σ), one skipped
abbrev sum3 : (x : ℕ) × (y : ℕ) × ℕ → ℕ
sum3 = λ (x , _ , z). x + z

-- nested: the inner pattern takes the first component apart
abbrev assoc : {A B C : Type 0} → (A × B) × C → A × (B × C)
assoc = λ ((a , b) , c). (a , (b , c))

abbrev two : ℕ
two = suc (suc zero)

-- a dependent Σ: the bound first component is a definition, so the second's type computes
abbrev Two : ℕ → Type 0
Two zero = ℕ
Two (suc _) = ℕ × ℕ

abbrev «use» : (p : (n : ℕ) × Two n) → ℕ
«use» = λ (n , t). elim n [ zero ↦ zero | suc _ ↦ suc zero ]

-- … and is DEFINED as the projection, not merely bound: `t.1` needs `Two n` to compute to a
-- pair, which it does because `n` is `suc zero` here (a bound `n` would leave `Two n` stuck)
abbrev second : ℕ
second = let (n , t) : (n : ℕ) × Two n = (suc zero , (zero , two)) in t.1

-- in `let`, typed and untyped, and after another binder
abbrev addPair : ℕ → ℕ × ℕ → ℕ
addPair k = λ (a , b). let (c , d) : ℕ × ℕ = swap (a , b) in k + c + d

abbrev total : ℕ
total = let (p , q) = assoc ((two , zero) , suc zero) in
  sum3 (p , two , (swap q).0) + addPair zero q + «use» (two , (zero , zero)) + second
