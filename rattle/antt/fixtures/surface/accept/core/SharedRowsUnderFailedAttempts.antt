-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A branching family with SHARED rows, many times in one declaration: a failed
-- optimistic attempt falls back to comparing both sides' one-layer unfoldings, and with
-- `D Y = P Y Y Y Y` all four arguments of `P` are ONE store row, so the fallback beneath each
-- failed attempt meets the same sub-judgments again and again — width to the power depth —
-- unless the record of decided conversion judgments answers them.
-- `F4 T1 ≡ F4 T2` holds (F0 drops its argument) but every same-head attempt on the way fails
-- late (T1 and T2 are Π-towers that differ after 100 domains). `one` is a single such
-- comparison: 4,703 / 4,709 elaboration / kernel steps with the record, 216,515 / 216,521
-- without it; `many` makes 56 of them in one declaration: 259,673 / 259,792 with the record,
-- 56 × 216 k without it.
-- Now (a kernel check also
-- remembers the judgment of a failed attempt, so a later attempt that would fail the same way
-- falls back at once) the KERNEL halves are 807 for `one` and 41,280 for `many`; the elaboration
-- halves stand, since no elaborator task remembers.

data P (A0 : Type 2) (A1 : Type 2) (A2 : Type 2) (A3 : Type 2) : Type 2 where
  mk : A0 → A1 → A2 → A3 → P A0 A1 A2 A3

abbrev D : Type 2 → Type 2
D Y = P Y Y Y Y

abbrev F0 : Type 2 → Type 2
F0 X = Type 1

abbrev F1 : Type 2 → Type 2
F1 X = D (F0 X)

abbrev F2 : Type 2 → Type 2
F2 X = D (F1 X)

abbrev F3 : Type 2 → Type 2
F3 X = D (F2 X)

abbrev F4 : Type 2 → Type 2
F4 X = D (F3 X)

abbrev T1 : Type 2
T1 = Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → (Type 1 → Type 1)

abbrev T2 : Type 2
T2 = Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1 → Type 1

abbrev one : ((x : F4 T1) → Type 0) → (x : F4 T2) → Type 0
one f = f

record R56 : Type 2 where
  a0 : (x : F4 T2) → Type 0
  a1 : (x : F4 T2) → Type 0
  a2 : (x : F4 T2) → Type 0
  a3 : (x : F4 T2) → Type 0
  a4 : (x : F4 T2) → Type 0
  a5 : (x : F4 T2) → Type 0
  a6 : (x : F4 T2) → Type 0
  a7 : (x : F4 T2) → Type 0
  a8 : (x : F4 T2) → Type 0
  a9 : (x : F4 T2) → Type 0
  a10 : (x : F4 T2) → Type 0
  a11 : (x : F4 T2) → Type 0
  a12 : (x : F4 T2) → Type 0
  a13 : (x : F4 T2) → Type 0
  a14 : (x : F4 T2) → Type 0
  a15 : (x : F4 T2) → Type 0
  a16 : (x : F4 T2) → Type 0
  a17 : (x : F4 T2) → Type 0
  a18 : (x : F4 T2) → Type 0
  a19 : (x : F4 T2) → Type 0
  a20 : (x : F4 T2) → Type 0
  a21 : (x : F4 T2) → Type 0
  a22 : (x : F4 T2) → Type 0
  a23 : (x : F4 T2) → Type 0
  a24 : (x : F4 T2) → Type 0
  a25 : (x : F4 T2) → Type 0
  a26 : (x : F4 T2) → Type 0
  a27 : (x : F4 T2) → Type 0
  a28 : (x : F4 T2) → Type 0
  a29 : (x : F4 T2) → Type 0
  a30 : (x : F4 T2) → Type 0
  a31 : (x : F4 T2) → Type 0
  a32 : (x : F4 T2) → Type 0
  a33 : (x : F4 T2) → Type 0
  a34 : (x : F4 T2) → Type 0
  a35 : (x : F4 T2) → Type 0
  a36 : (x : F4 T2) → Type 0
  a37 : (x : F4 T2) → Type 0
  a38 : (x : F4 T2) → Type 0
  a39 : (x : F4 T2) → Type 0
  a40 : (x : F4 T2) → Type 0
  a41 : (x : F4 T2) → Type 0
  a42 : (x : F4 T2) → Type 0
  a43 : (x : F4 T2) → Type 0
  a44 : (x : F4 T2) → Type 0
  a45 : (x : F4 T2) → Type 0
  a46 : (x : F4 T2) → Type 0
  a47 : (x : F4 T2) → Type 0
  a48 : (x : F4 T2) → Type 0
  a49 : (x : F4 T2) → Type 0
  a50 : (x : F4 T2) → Type 0
  a51 : (x : F4 T2) → Type 0
  a52 : (x : F4 T2) → Type 0
  a53 : (x : F4 T2) → Type 0
  a54 : (x : F4 T2) → Type 0
  a55 : (x : F4 T2) → Type 0

abbrev many : ((x : F4 T1) → Type 0) → R56
many f = record { a0 = f; a1 = f; a2 = f; a3 = f; a4 = f; a5 = f; a6 = f; a7 = f; a8 = f; a9 = f; a10 = f; a11 = f; a12 = f; a13 = f; a14 = f; a15 = f; a16 = f; a17 = f; a18 = f; a19 = f; a20 = f; a21 = f; a22 = f; a23 = f; a24 = f; a25 = f; a26 = f; a27 = f; a28 = f; a29 = f; a30 = f; a31 = f; a32 = f; a33 = f; a34 = f; a35 = f; a36 = f; a37 = f; a38 = f; a39 = f; a40 = f; a41 = f; a42 = f; a43 = f; a44 = f; a45 = f; a46 = f; a47 = f; a48 = f; a49 = f; a50 = f; a51 = f; a52 = f; a53 = f; a54 = f; a55 = f }
