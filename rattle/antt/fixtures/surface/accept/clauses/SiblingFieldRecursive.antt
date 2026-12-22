-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The call `bad (cons (suc x) nil) n` varies the first argument, its recursive field too. The recursion is on `n`, the second argument, with the list
-- in its reach (matches §11.3, §11.5). Guards against a refusal as `NotStructural`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List : Type 0 where
  nil : List
  cons : ℕ → List → List

abbrev bad : List → ℕ → ℕ
bad nil n = n
bad (cons x xs) zero = x
bad (cons x xs) (suc n) = bad (cons (suc x) nil) n
