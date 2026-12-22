-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The subtype's base is a type.

data Two : Type 0 where
  a : Two
  b : Two

ok : (y : Two) (x : Sub Two [0 = 1 ↦ []]) → Two
ok = λ y x. y
