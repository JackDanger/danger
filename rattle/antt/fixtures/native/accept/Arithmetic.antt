-- expect: accept
-- nf: answer
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The `nat` extension on closed terms: a numeral at ℕᴺ is
-- a literal, a constructor applied to one is one, and each native operation on numerals is
-- the native answer. Every equation here is by `refl`, so the kernel's conversion decides it.
from Prim.Native.Nat.Ordering use eq as eqᴺ
from Prim.Native.Nat.Ordering use gt as gtᴺ
from Prim.Native.Nat.Ordering use lt as ltᴺ
from Prim.Native.Nat use ℕ as ℕᴺ, zero as zeroᴺ, suc as sucᴺ, ◌+◌ as ◌+ᴺ◌, ◌*◌ as ◌*ᴺ◌, ◌-◌ as ◌∸ᴺ◌, ◌/◌ as ◌/ᴺ◌, ◌%◌ as ◌%ᴺ◌, compare as compareᴺ, Ordering as Ordᴺ, divmod as divmodᴺ

abbrev zero-is : Id ℕᴺ zeroᴺ 0
zero-is = refl

abbrev suc-folds : Id ℕᴺ (sucᴺ (sucᴺ 3)) 5
suc-folds = refl

abbrev sum : Id ℕᴺ (2 +ᴺ 3) 5
sum = refl

abbrev product : Id ℕᴺ (6 *ᴺ 7) 42
product = refl

-- truncated subtraction
abbrev monus : Id ℕᴺ (7 ∸ᴺ 3) 4
monus = refl

abbrev monus-floor : Id ℕᴺ (3 ∸ᴺ 7) 0
monus-floor = refl

abbrev quotient : Id ℕᴺ (17 /ᴺ 5) 3
quotient = refl

abbrev remainder : Id ℕᴺ (17 %ᴺ 5) 2
remainder = refl

-- by zero: quotient zero, remainder the dividend
abbrev quotient-by-zero : Id ℕᴺ (17 /ᴺ 0) 0
quotient-by-zero = refl

abbrev remainder-by-zero : Id ℕᴺ (17 %ᴺ 0) 17
remainder-by-zero = refl

abbrev both : Id (ℕᴺ × ℕᴺ) (divmodᴺ 17 5) (3, 2)
both = refl

abbrev less : Id Ordᴺ (compareᴺ 3 7) ltᴺ
less = refl

abbrev same : Id Ordᴺ (compareᴺ 7 7) eqᴺ
same = refl

abbrev more : Id Ordᴺ (compareᴺ 7 3) gtᴺ
more = refl

-- past the machine word, where no unary computation could follow
abbrev big-product : Id ℕᴺ (12345678901234567890 *ᴺ 98765432109876543210) 1219326311370217952237463801111263526900
big-product = refl

abbrev big-compare : Id Ordᴺ (compareᴺ 1219326311370217952237463801111263526900 1219326311370217952237463801111263526901) ltᴺ
big-compare = refl

-- an ordinary function by clauses runs on a numeral: the eliminator takes it a layer at a time
abbrev pred : ℕᴺ → ℕᴺ
pred zeroᴺ = zeroᴺ
pred (sucᴺ n) = n

abbrev pred-big : Id ℕᴺ (pred 12345678901234567890) 12345678901234567889
pred-big = refl

-- and one that builds its result with constructors gives a numeral
abbrev double : ℕᴺ → ℕᴺ
double zeroᴺ = zeroᴺ
double (sucᴺ n) = sucᴺ (sucᴺ (double n))

abbrev double-is : Id ℕᴺ (double 100 +ᴺ 1000000000000) 1000000000200
double-is = refl

abbrev answer : ℕᴺ
answer = (12345678901234567890 *ᴺ 98765432109876543210) %ᴺ 1000000007
