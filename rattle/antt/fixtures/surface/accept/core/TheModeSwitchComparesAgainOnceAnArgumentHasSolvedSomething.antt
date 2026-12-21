-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The λ makes `use` look ahead (docs/elaborator/s4-bidirectional-rules.md §4.5): its result type is compared with the type of `outer`'s first parameter
-- before `use`'s arguments are read. With `a` and `B` open that comparison waits, and it leaves `outer`'s `{c}` open. `mkE zero` then solves `a`. Since
-- something has been solved, the mode switch compares the type of `use …` with the expected type once more. That comparison solves `{c}`, which the
-- tuple in `outer`'s second argument needs. Were it spared here, as it is where nothing has been solved, the tuple would be refused
-- (`ExpectedRecord`): the first comparison is not run again before `B` is known, and only `outer`'s third argument decides `B`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data E : ℕ → Type 0 where
  mkE : (k : ℕ) → E k

data BW : Bool → Type 0 where
  bw : (b : Bool) → BW b

abbrev Fb : Bool → Type 0
Fb true = ℕ
Fb false = ℕ → ℕ

abbrev sel : (b : Bool) → ℕ → Fb b
sel true n = n
sel false n = λ m. n

abbrev K : (T : Type 0) → T → Type 1
K T t = Type 0

data R5 (X : Type 0) (B : Bool) (t : Fb B) (Y : K (Fb B) t) : Type 1 where
  mk5 : R5 X B t Y

abbrev «use» : {X : Type 0} {B : Bool} {a : ℕ} → (ℕ → X) → E a → R5 X B (sel B a) (ℕ × ℕ)
«use» f e = mk5

abbrev outer : {c : Type 0} {B : Bool} → R5 (ℕ × ℕ) B (sel B zero) c → (ℕ → c) → BW B → ℕ
outer r g w = zero

abbrev test : ℕ
test = outer («use» (λ n. (n , n)) (mkE zero)) (λ n. (n , n)) (bw true)
