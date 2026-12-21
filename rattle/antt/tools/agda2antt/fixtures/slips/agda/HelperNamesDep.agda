-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HelperNamesDep where
open import Base

-- A definition 'λ₀' in a submodule called 'h': the converter spells it 'h-λ₀'.
module h where
  λ₀ : ℕ → ℕ
  λ₀ _ = suc (suc (suc zero))
