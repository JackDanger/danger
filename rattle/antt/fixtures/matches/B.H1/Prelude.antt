-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data L : Type 0 where
  nl : L
  cons : ℕ → L → L
  sw : (a : ℕ) (l : L) (i : 𝕀) → L [ i = 0 ↦ cons a l | i = 1 ↦ cons a l ]
