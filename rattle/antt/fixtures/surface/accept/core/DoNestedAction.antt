-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A nested action `(← t)` in a statement of a `do` block is `x ← t` just before that statement, and `x` in its place
-- (docs/elaborator/s2-lexing-layout-mixfix.md §2.3 "`do`"). Each definition by a block equals the text that it
-- stands for by `refl`. The actions of one statement run from left to right, one inside another first. The last shape, two actions inside a closed
-- operator beside infix ones, is a contract of Rattle's, the use that it was asked for.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev W : Type 0 → Type 1
W A = (A → Type 0) → Type 0

infixl 1 ◌>>=◌ ◌>>◌
abbrev ◌>>=◌ : {A B : Type 0} → W A → (A → W B) → W B
m >>= f = λ k. m (λ a. f a k)

abbrev ◌>>◌ : {A B : Type 0} → W A → W B → W B
m >> n = m >>= (λ _. n)

abbrev claim : Type 0 → W ℕ
claim P = λ _. P

infix 4 ◌≤◌
abbrev ◌≤◌ : ℕ → ℕ → Type 0
n ≤ m = Id ℕ n m

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev ⌜◌⌝ : Type 0 → W ℕ
⌜ P ⌝ = claim P

data At : ℕ → Type 0 where
  here : (n : ℕ) → At n

abbrev pick : {n : ℕ} → At n → Type 0
pick {n = n} _ = Id ℕ n n

record Two : Type 0 where
  one : ℕ
  two : ℕ

mod _ (dst src : W ℕ) (next : ℕ → W ℕ) (Same : ℕ → ℕ → Type 0) (pair : ℕ × ℕ → Type 0) (both : Two → Type 0) where
  -- in the last statement, from left to right
  abbrev last : W ℕ
  last = do claim (Same (← dst) (← src))

  abbrev last-written-out : W ℕ
  last-written-out = dst >>= (λ d. src >>= (λ s. claim (Same d s)))

  abbrev last-same : Id (W ℕ) last-written-out last
  last-same = refl

  -- on the right of a `←`, one inside another: the inner one first
  abbrev inner-first : W ℕ
  inner-first = do
    x ← next (← next (← dst))
    claim (Same x (← src))

  abbrev inner-first-written-out : W ℕ
  inner-first-written-out = dst >>= (λ d. next d >>= (λ n. next n >>= (λ x. src >>= (λ s. claim (Same x s)))))

  abbrev inner-first-same : Id (W ℕ) inner-first-written-out inner-first
  inner-first-same = refl

  -- in a statement with others after it, and in the value of a `let` statement
  abbrev then-and-let : W ℕ
  then-and-let = do
    claim (Same zero (← dst))
    let y : ℕ = suc (← src)
    claim (Same y y)

  abbrev then-and-let-written-out : W ℕ
  then-and-let-written-out = dst >>= (λ d. claim (Same zero d) >> (src >>= (λ s. let y : ℕ = suc s in claim (Same y y))))

  abbrev then-and-let-same : Id (W ℕ) then-and-let-written-out then-and-let
  then-and-let-same = refl

  -- through brackets, a tuple, a record's values and an implicit argument
  abbrev through : W ℕ
  through = do
    claim (pair ((← dst), suc (← src)))
    claim (both (record { one = (← dst); two = (← src) }))
    claim (pick {n = (← dst)} (here _))

  abbrev through-written-out : W ℕ
  through-written-out =
      dst >>= (λ d. src >>= (λ s. claim (pair (d, suc s)) >>
      (dst >>= (λ d'. src >>= (λ s'. claim (both (record { one = d'; two = s' })) >>
      (dst >>= (λ d''. claim (pick {n = d''} (here _)))))))))

  abbrev through-same : Id (W ℕ) through-written-out through
  through-same = refl

  -- through an arrow that binds nothing, from both sides: no arrow guards an action
  abbrev arrow : W ℕ
  arrow = do claim (Same zero (← dst) → Same (← src) zero → Same zero (← next zero))

  abbrev arrow-written-out : W ℕ
  arrow-written-out = dst >>= (λ d. src >>= (λ s. next zero >>= (λ n. claim (Same zero d → Same s zero → Same zero n))))

  abbrev arrow-same : Id (W ℕ) arrow-written-out arrow
  arrow-same = refl

  -- one inside another first, through an arrow too
  abbrev arrow-inside : W ℕ
  arrow-inside = do claim (Same zero (← claim (Same zero (← dst) → Same zero (← src))))

  abbrev arrow-inside-written-out : W ℕ
  arrow-inside-written-out = dst >>= (λ d. src >>= (λ s. claim (Same zero d → Same zero s) >>= (λ c. claim (Same zero c))))

  abbrev arrow-inside-same : Id (W ℕ) arrow-inside-written-out arrow-inside
  arrow-inside-same = refl

  -- a bracket inside an action that a print need not keep
  abbrev bracketed : W ℕ
  bracketed = do claim (Same zero (← next ((suc zero))))

  abbrev bracketed-written-out : W ℕ
  bracketed-written-out = next (suc zero) >>= (λ n. claim (Same zero n))

  abbrev bracketed-same : Id (W ℕ) bracketed-written-out bracketed
  bracketed-same = refl

  -- as what an `elim` matches on
  abbrev scrutinee : W ℕ
  scrutinee = do elim (← dst) [ zero ↦ src | suc n ↦ next n ]

  abbrev scrutinee-written-out : W ℕ
  scrutinee-written-out = dst >>= (λ d. elim d [ zero ↦ src | suc n ↦ next n ])

  abbrev scrutinee-same : Id (W ℕ) scrutinee-written-out scrutinee
  scrutinee-same = refl

  -- what a statement binds reaches the actions of the later ones; any number of brackets
  abbrev reaches : W ℕ
  reaches = do
    a ← dst
    claim (Same a ((((← next a)))))

  abbrev reaches-written-out : W ℕ
  reaches-written-out = dst >>= (λ a. next a >>= (λ n. claim (Same a n)))

  abbrev reaches-same : Id (W ℕ) reaches-written-out reaches
  reaches-same = refl

  -- a `do` block inside a statement lifts its own
  abbrev its-own : W ℕ
  its-own = do
    x ← (do next (← dst))
    claim (Same x x)

  abbrev its-own-written-out : W ℕ
  its-own-written-out = (dst >>= (λ d. next d)) >>= (λ x. claim (Same x x))

  abbrev its-own-same : Id (W ℕ) its-own-written-out its-own
  its-own-same = refl

  -- a sequence is flat, so the parts of operators, closed ones too, stand beside the actions
  abbrev contract : ℕ → W ℕ
  contract at = do ⌜ at + (← src) ≤ (← dst) ⌝

  abbrev contract-written-out : ℕ → W ℕ
  contract-written-out at = src >>= (λ s. dst >>= (λ d. ⌜ at + s ≤ d ⌝))

  abbrev contract-same : (at : ℕ) → Id (W ℕ) (contract-written-out at) (contract at)
  contract-same at = refl

-- `◌>>=◌` is whatever is in scope where the block stands: here a block's parameter (a field of an opened record: DoNestedActionByAnOpenedField.antt)
mod _ (C : Type 0) (◌>>=◌ : C → (ℕ → C) → C) (get : C) (unit : ℕ → C) where
  abbrev by-a-parameter : C
  by-a-parameter = do unit (suc (← get))

  abbrev by-a-parameter-written-out : C
  by-a-parameter-written-out = ◌>>=◌ get (λ x. unit (suc x))

  abbrev by-a-parameter-same : Id C by-a-parameter-written-out by-a-parameter
  by-a-parameter-same = refl

-- `←` stays a name: alone in brackets, and escaped
abbrev named : (ℕ → ℕ) → ℕ
named «←» = («←» zero)

abbrev handed-on : (ℕ → ℕ) → ℕ → ℕ
handed-on «←» = (←)
