-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The matches specification, 12.1 with 11.8, 2 to 4; docs/elaborator/s4-bidirectional-rules.md §4.10. In a case of `elim m [ … ]` the name `m` may not be used: but what a recursive call
-- has at a place that is only compared is dropped, so a use there is none. What goes into the term is what the recursion's node binds again. `ticket`: the first argument is
-- compared; the second is taken, and its text writes no `m`: what `ign` leaves out is `ign`'s own, whatever it is decided to name. `along-the-path`: of `cons m nil` the node takes the second field
-- alone, and the text shows the constructor. `nothing-taken`: the call writes the pattern again, so nothing of `m` goes into the term, which is the bare hypothesis at `j`: no reading of the text can
-- differ from the term. `drops-it`: `K1 n x` is taken, and is `n`. `pinned`: `{n = n}` stands in the recursion's reach only as the index of the matched argument's type, and 11.8, 5's `refl` holds it to the part's own
-- index: the call has no choice there (`{n = zero}` would be refused); and `d`, a `_` that is still open at the call's end, is no use. A GAIN: the compiler of matches before this one refused `nothing-taken` (`ScrutineeInCase`, at the `m` of the call), and `along-the-path` for another cause (`NotStructural`).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

-- (a type of a `mutual` signature with a path constructor has no `Below`, so the recursion's node is the split on the second argument itself, beneath the split on the first)
mutual
  data A : Type 0 where
    a0 : A
    a1 : A → A
    ab : B → A
  data B : Type 0 where
    b0 : B
  data S : Type 0 where
    base : S
    loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]

data Px : ℕ → Type 0 where
  px : (n : ℕ) → Px n

abbrev ign : {k : ℕ} → Px k → ℕ
ign {k} p = k

abbrev ticket : ℕ → ℕ → ℕ
ticket zero y = y
ticket (suc m) y = let q = px (suc m) in elim m [ zero ↦ ticket m (ign q) | suc k ↦ zero ]

abbrev along-the-path : L → A → ℕ
along-the-path nil y = zero
along-the-path (cons m xs) a0 = m
along-the-path (cons m xs) (a1 j) = elim m [ zero ↦ along-the-path (cons m nil) j | suc k ↦ zero ]
along-the-path (cons m xs) (ab b) = zero

abbrev nothing-taken : L → A → ℕ
nothing-taken nil y = zero
nothing-taken (cons m xs) a0 = m
nothing-taken (cons m xs) (a1 j) = elim m [ zero ↦ nothing-taken (cons m xs) j | suc k ↦ zero ]
nothing-taken (cons m xs) (ab b) = zero

abbrev K1 : ℕ → ℕ → ℕ
K1 a b = a

abbrev drops-it : (n m : ℕ) → Id ℕ n m → L → ℕ
drops-it n m refl nil = n
drops-it n m refl (cons x xs) = elim x [ zero ↦ drops-it n (K1 n x) refl xs | suc j ↦ zero ]

data Eq {A : Type 0} (x : A) : (x' : A) → Type 0 where
  rfl : Eq {A = A} x x

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev pinned : {n : ℕ} → Vec ℕ n → ℕ → ℕ
pinned vnil w = w
pinned {n = suc n} (vcons a xs) w = elim n [ zero ↦ (let d : ℕ = _ in let r : ℕ = pinned {n = n} xs d in let e : Eq d zero = rfl in r) | suc k ↦ zero ]
