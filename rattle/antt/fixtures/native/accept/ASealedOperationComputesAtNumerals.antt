-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A native operation computes wherever its arguments come to numerals: written so, by a definition, after a substitution, nested,
-- under constructors, at the ends of a path, in a type (docs/kernel/sealed.md, "A sealed native operation"). Two stuck calls are
-- equal when their arguments are. The claims are the reference checker's own probes of the rule, as surface text.
from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, min, max, compare, Ordering

abbrev two' : ℕ
two' = 2

abbrev inc : ℕ → ℕ
inc x = x + 1

abbrev plus2 : ℕ → ℕ
plus2 = ◌+◌ 2

abbrev pred' : ℕ → ℕ
pred' zero = zero
pred' (suc n) = n

abbrev at-literals : Id ℕ (2 + 3) 5
at-literals = refl

abbrev times : Id ℕ (2 * 3) 6
times = refl

abbrev minus : Id ℕ (5 - 3) 2
minus = refl

abbrev quotient : Id ℕ (7 / 2) 3
quotient = refl

abbrev remainder : Id ℕ (7 % 2) 1
remainder = refl

abbrev power : Id ℕ (2 ^ 3) 8
power = refl

abbrev least : Id ℕ (min 2 3) 2
least = refl

abbrev greatest : Id ℕ (max 2 3) 3
greatest = refl

abbrev enumeration : Id Ordering (compare 2 3) Ordering.lt
enumeration = refl

abbrev constructors : Id ℕ (suc (suc zero) + suc zero) 3
constructors = refl

abbrev by-a-definition : Id ℕ (two' + two') 4
by-a-definition = refl

abbrev nested : Id ℕ ((1 + 1) + (2 * 2)) 6
nested = refl

abbrev after-a-substitution : Id ℕ (inc 2) 3
after-a-substitution = refl

abbrev the-last-argument-later : Id ℕ (plus2 3) 5
the-last-argument-later = refl

abbrev an-eliminator-on-it : Id ℕ (pred' (2 + 3)) 4
an-eliminator-on-it = refl

abbrev eta : Id (ℕ → ℕ) (◌+◌ 2) (λ n. 2 + n)
eta = refl

abbrev stuck-by-arguments : (x : ℕ) → Id ℕ (x + 1) (x + (0 + 1))
stuck-by-arguments x = refl

abbrev at-the-ends : (p : (i : 𝕀) → ℕ [ i = 0 ↦ 2 | i = 1 ↦ 2 ]) → (j : 𝕀) → (ℕ [ j = 0 ↦ 3 | j = 1 ↦ 3 ])
at-the-ends p j = p j + 1

abbrev at-the-ends-deep : (p : (i : 𝕀) → ℕ [ i = 0 ↦ 2 | i = 1 ↦ 2 ]) → (j : 𝕀) → (ℕ [ j = 0 ↦ 5 | j = 1 ↦ 5 ])
at-the-ends-deep p j = suc (suc (p j)) + 1

abbrev an-eliminator-at-the-ends : (p : (i : 𝕀) → ℕ [ i = 0 ↦ 2 | i = 1 ↦ 2 ]) → (j : 𝕀) → (ℕ [ j = 0 ↦ 2 | j = 1 ↦ 2 ])
an-eliminator-at-the-ends p j = pred' (p j + 1)

abbrev in-a-type : (P : ℕ → Type 0) → P (2 + 3) → P 5
in-a-type P p = p
