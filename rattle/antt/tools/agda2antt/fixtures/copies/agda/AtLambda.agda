-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Applied at a λ: the original's parameter stands applied in a constructor's type.
module AtLambda where

open import Base
open import ParamF (λ X → X)

w : Wrap
w = wrap (suc zero)

unwrap-w : unwrap w ≡ suc zero
unwrap-w = refl
