-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Constructors with a hidden field named item. No constructor called item is in scope here.
module Tagged where

open import Base

data Tagged : Set where
  mk : {item : ℕ} → Bool → Tagged

-- here the field stays hidden in antt too: the index determines it
data Same : ℕ → Set where
  same : (n : ℕ) → Same n

data Holder : Set where
  hold : {item : ℕ} → Same item → Holder
