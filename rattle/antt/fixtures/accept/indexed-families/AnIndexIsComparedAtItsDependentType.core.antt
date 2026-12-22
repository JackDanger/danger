-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An index is compared at its type, which names the indices before it.

U : Type 0
U = {}

data D : (C : Type 0) → C → Type 1 where
  mk : (C : Type 0) → (x : C) → D C x

t : (x y : U) → D U y
t = λ x y. mk U x
