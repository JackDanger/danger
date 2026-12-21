-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An element of the line's start.

data Id (A : Type 0) (a : A) : (b : A) → Type 0 where
  refl : Id A a a

ok : (A : Type 0) (a : A) → Id A a a
ok = λ A a. fcoe 0 1 (z. Id A a a) refl
