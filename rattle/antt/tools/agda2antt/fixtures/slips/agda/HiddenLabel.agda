-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A hidden argument's name is a LABEL (call sites write '{x′ = …}'), so the converter cannot
-- prime it; the other binders of the signature must keep off it. The unnamed first argument is
-- printed x, so the explicit x would be printed x′, like the hidden one: 'x ≡ x′' then read
-- 'x′ ≡ x′'. 'use' fits the right type only. The same in a data constructor's type.
module HiddenLabel where

open import Base

f : ℕ → (x : ℕ) {x′ : ℕ} → x ≡ x′ → ℕ
f _ x p = x

use : (a b : ℕ) → a ≡ b → ℕ
use a b p = f zero a {b} p

data D : Set where
  c : ℕ → (x : ℕ) {x′ : ℕ} → x ≡ x′ → D

mkD : (a b : ℕ) → a ≡ b → D
mkD a b p = c zero a {b} p
