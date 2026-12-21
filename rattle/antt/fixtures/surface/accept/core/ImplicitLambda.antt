-- expect: accept
-- nf: k
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Implicit λ-insertion when a body is checked against its own signature (s4 §4.11): a leading
-- implicit is bound by the body's own `λ {A}.` when written, and inserted silently otherwise.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev const {ℓ} : {A : Type ℓ} {B : Type ℓ} → A → B → A
const = λ {A} a b. a

abbrev const' {ℓ} : {A : Type ℓ} {B : Type ℓ} → A → B → A
const' a b = a

abbrev flip {ℓ} : {A B C : Type ℓ} → (A → B → C) → B → A → C
flip {B = X} f = λ x a. f a x

abbrev k : ℕ
k = flip {0} {A = ℕ} {B = ℕ} {C = ℕ} (const' {0} {A = ℕ} {B = ℕ}) zero (suc zero)
