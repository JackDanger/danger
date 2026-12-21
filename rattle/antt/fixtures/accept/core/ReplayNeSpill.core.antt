-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Evaluation — the postponed replay of argument frames over a glued value (docs/kernel/
-- has the theory; this is the bulk append):
-- a postponed spine replay meets a NEUTRAL head (the variable h, reached through
-- ap's body) with twelve argument frames still to apply: more than SPINE_INLINE (8), so the bulk
-- append spills its inline buffer. The normal form and the conversions pin order and count.
ap : (A : Type 0) → A → A
ap = λ A x. x

F : Type 0 → Type 0
F = λ N. N → N → N → N → N → N → N → N → N → N → N → N → N

t : (N : Type 0) (h : F N) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : N) → N
t = λ N h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12. ap (F N) h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12

tEq : (N : Type 0) (h : F N) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : N) → Path N (t N h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12) (h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)
tEq = λ N h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12. ⟨_⟩ h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12

-- the same through two glued layers and a partial application in the middle (from > 0 twice)
t9 : (N : Type 0) (h : F N) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : N) → N
t9 = λ N h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12. ap (N → N → N → N) (ap (F N) h x1 x2 x3 x4 x5 x6 x7 x8 x9) x10 x11 x12

t9Eq : (N : Type 0) (h : F N) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : N) → Path N (t9 N h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12) (t N h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)
t9Eq = λ N h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12. ⟨_⟩ h x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
