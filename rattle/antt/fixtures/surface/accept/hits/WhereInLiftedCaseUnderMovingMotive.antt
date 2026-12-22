-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A lifted case that uses a `where`-bound function, beneath a later motive that moves a variable
-- the matched one's type mentions: `north2`'s case splits `n`, so it is made a definition
-- (`merid2`'s case splits its field `c` at the cube's type, matches §6.5), and its
-- `zero` leaf applies `hlp`, whose reference names its clause's whole context — the dead
-- `x : Susp2 (T b)` included. The `c`-split's motive beneath `merid2` generalizes `b`; had the
-- helper stayed folded in the case, `x` would enter the case's telescope and the reference would
-- meet `x : Susp2 (T b)` under `b ↦ b'` — ill-typed, though the program is fine (the rule
-- before cases were definitions admits it, with the normal form below). Since where-helpers are closed over their support, the reference no longer carries the dead `x` at all.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Susp2 (A : Type 0) : Type 0 where
  north2 south2 : Susp2 A
  merid2 : (c : Bool) (i : 𝕀) → Susp2 A [ i = 0 ↦ north2 | i = 1 ↦ south2 ]
abbrev T : Bool → Type 0
T = elim [ true ↦ ℕ | false ↦ Bool ]
abbrev one : ℕ
one = suc zero
abbrev h : (b : Bool) → Susp2 (T b) → ℕ → ℕ
h b north2 zero = hlp zero where
  hlp : ℕ → ℕ
  hlp k = k
h b north2 (suc n) = zero
h b south2 zero = zero
h b south2 (suc n) = zero
h b (merid2 true i) zero = zero
h b (merid2 true i) (suc n) = zero
h b (merid2 false i) zero = zero
h b (merid2 false i) (suc n) = zero
abbrev probe : (i : 𝕀) → ℕ
probe i = h true (merid2 true i) one
