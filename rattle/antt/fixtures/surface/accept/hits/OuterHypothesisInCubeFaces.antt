-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An OUTER recursion (on the first argument) used in the point cases, and a recursion through
-- a sibling field split beneath `loop`'s pending cube: the inner hypothesis is a line whose
-- faces are the point cases' terms — which name the outer hypothesis. matches §13 checks each
-- hypothesis's reading at its type with the outer hypotheses that type mentions read as THEIR
-- readings (the function at the outer field), so the face `h (w base zero) (suc c)` meets the
-- reading's own unfolding of `ga` there (matches §13; with the outer hypothesis left opaque this was an
-- Internal error).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Wrap : Type 0 where
  w : S¹ → ℕ → Wrap
abbrev one : ℕ
one = suc zero
abbrev two : ℕ
two = suc one

abbrev ga : ℕ → Wrap → ℕ → ℕ
ga zero p c = c
ga (suc k) (w base zero) c = ga k (w base zero) (suc c)
ga (suc k) (w base (suc n)) c = ga (suc k) (w base n) (suc c)
ga (suc k) (w (loop i) zero) c = ga k (w base zero) (suc c)
ga (suc k) (w (loop i) (suc n)) c = ga (suc k) (w (loop i) n) (suc c)
abbrev probe : (i : 𝕀) → ℕ
probe i = ga one (w (loop i) two) zero
