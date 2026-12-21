-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Inside a record declaration antt reads a bare name as the earlier field of that name, so an
-- IMPORTED name spelled like a field must be printed qualified there: 'c : x0 ≡ x' with x0 the
-- import came out 'c : … x x', field ≡ field, a record antt admitted. 'use' fits the right
-- type only. 'U' has an unnamed parameter, which the converter itself would print 'x'.
module FieldImport where

open import Base
open import FieldImportDep renaming (x to x0)

record R : Set where
  field
    x : ℕ
    c : x0 ≡ x

use : (r : R) → x0 ≡ R.x r
use r = R.c r

record U (_ : ℕ) : Set where
  field
    x : ℕ
    d : x ≡ zero

mu : U (suc zero)
mu = record { x = zero ; d = refl }
