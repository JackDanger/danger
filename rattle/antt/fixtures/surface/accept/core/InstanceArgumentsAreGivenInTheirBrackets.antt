-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An instance binder `⦃x : A⦄` stands where an implicit binder may, and its argument is given, matched and bound in the same brackets
-- (docs/elaborator/s4-bidirectional-rules.md §4.11). Nothing in the signature has to determine it.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true : Bool
  false : Bool

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

record Ord (A : Type 0) : Type 0 where
  le : A → A → Bool

abbrev leb : ℕ → ℕ → Bool
leb zero n = true
leb (suc m) zero = false
leb (suc m) (suc n) = leb m n

abbrev up : Ord ℕ
up = record { le = leb }

abbrev down : Ord ℕ
down = record { le = λ m n. leb n m }

abbrev pick : {A : Type 0} → Bool → A → A → A
pick true a b = a
pick false a b = b

abbrev max : {A : Type 0} ⦃o : Ord A⦄ → A → A → A
max ⦃o⦄ p q = pick (o.le p q) q p

abbrev renamed : {A : Type 0} ⦃o : Ord A⦄ → A → A → A
renamed ⦃o = by⦄ p q = max ⦃o = by⦄ p q

abbrev by_a_lambda : {A : Type 0} ⦃o : Ord A⦄ → A → A → A
by_a_lambda = λ ⦃o⦄ p q. max ⦃o = o⦄ p q

abbrev by_a_lambda_renamed : {A : Type 0} ⦃o : Ord A⦄ → A → A → A
by_a_lambda_renamed = λ {A} ⦃o = by⦄ p q. max {A = A} ⦃o = by⦄ p q

greatest : Eq ℕ (max ⦃o = up⦄ zero (suc zero)) (suc zero)
greatest = rfl

least : Eq ℕ (renamed ⦃o = down⦄ zero (suc zero)) zero
least = rfl

-- after an explicit argument, two in one group, and one that no clause names
abbrev both : {A : Type 0} → A → ⦃o o' : Ord A⦄ → A → Bool
both p ⦃o' = second⦄ q = second.le p q

the_second : Eq Bool (both zero ⦃o = up⦄ ⦃o' = down⦄ (suc zero)) false
the_second = rfl

-- one name in both brackets is two positions
abbrev twice : ⦃x : Bool⦄ → {x : Type 0} → x → x → x
twice ⦃x = b⦄ {x = A} p q = pick {A = A} b p q

both_given : Eq ℕ (twice ⦃x = false⦄ {x = ℕ} zero (suc zero)) (suc zero)
both_given = rfl

-- by cases, and handed on in a recursive call
abbrev times : ⦃n : ℕ⦄ → ℕ → ℕ
times ⦃n = zero⦄ m = m
times ⦃n = suc n⦄ m = suc (times ⦃n = n⦄ m)

two : Eq ℕ (times ⦃n = suc zero⦄ (suc zero)) (suc (suc zero))
two = rfl

-- a data type's parameter: left out or written in the constructors' types, and left to the types at a use
data Sorted (A : Type 0) ⦃o : Ord A⦄ : Type 0 where
  empty : Sorted A
  put : A → Sorted A ⦃o = o⦄ → Sorted A

abbrev insert : {A : Type 0} ⦃o : Ord A⦄ → A → Sorted A ⦃o = o⦄ → Sorted A ⦃o = o⦄
insert a s = put a s

forced : ℕ → Sorted ℕ ⦃o = down⦄ → Sorted ℕ ⦃o = down⦄
forced n s = insert ⦃o = _⦄ n s

-- a constructor's field
data Packed : Type 1 where
  pack : (A : Type 0) ⦃o : Ord A⦄ → A → A → Packed
  first : ⦃o : Ord ℕ⦄ → ℕ → Packed

abbrev ordered : Packed → Bool
ordered (pack A ⦃o⦄ p q) = o.le p q
ordered (first ⦃o = by⦄ n) = by.le n n

abbrev ordered_by_elim : Packed → Bool
ordered_by_elim x = elim x [ pack A ⦃o⦄ p q ↦ o.le p q | first n ↦ true ]

packed : Eq Bool (ordered (pack ℕ ⦃o = up⦄ zero (suc zero))) true
packed = rfl

bare : Packed
bare = let f = first ⦃o = up⦄ in f zero

-- a record's parameter, and a binder of a field's type
record Bounded (A : Type 0) ⦃o : Ord A⦄ : Type 0 where
  bound : A
  under : ⦃o' : Ord A⦄ → A → Bool

abbrev bounded : Bounded ℕ ⦃o = up⦄
bounded = record { bound = zero; under = λ ⦃o'⦄ n. o'.le n zero }

is_under : Eq Bool (bounded.under ⦃o' = down⦄ (suc zero)) true
is_under = rfl

-- a block's parameter, and a `where` function's binder
mod _ {A : Type 0} ⦃o : Ord A⦄ where
  abbrev min : A → A → A
  min p q = pick (o.le p q) p q

smallest : Eq ℕ (min ⦃o = up⦄ zero (suc zero)) zero
smallest = rfl

abbrev local : ℕ → ℕ
local n = go ⦃o = up⦄ n
  where
    go : ⦃o : Ord ℕ⦄ → ℕ → ℕ
    go ⦃o⦄ m = max ⦃o = o⦄ m n

-- as a head it is given, as an explicit binder is
record Carrier : Type 1 where
  F : Type 0 → Type 0

abbrev under_its_field : ⦃c : Carrier⦄ {A : Type 0} → c.F A → c.F A
under_its_field x = x
