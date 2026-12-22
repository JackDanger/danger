-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A member of a `mutual` block whose case a sibling's path case reads, `fa g (lf k) = h … zero`, with `h`'s first argument written out. (A blank there
-- is open at the body's end, matches §9.7.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mutual
  data NodeH : Type 0 where
    lf : ℕ → NodeH
  data ChainH : Type 0 where
    cc : NodeH → ChainH
    lk : (k : ℕ) (i : 𝕀) → ChainH [ i = 0 ↦ cc (lf k) | i = 1 ↦ cc (lf k) ]

abbrev W : ℕ → Type 0
W zero = ℕ
W (suc n) = ℕ

abbrev h : (n : ℕ) → W n → ℕ
h zero w = w
h (suc n) w = w

abbrev mutual
  fa : (g : ℕ → ℕ) → NodeH → ℕ
  fa g (lf k) = h zero zero
  fb : (g : ℕ → ℕ) → ChainH → ℕ
  fb g (cc x) = fa g x
  fb g (lk k i) = zero
