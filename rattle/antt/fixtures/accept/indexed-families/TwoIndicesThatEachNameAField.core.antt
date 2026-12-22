-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Each of two indices of a constructor's target names a field.

data N : Type 0 where
  z : N
  s : N → N

data W : N → N → Type 0 where
  c : (n m : N) → W n m

t : W (s z) z
t = c (s z) z
