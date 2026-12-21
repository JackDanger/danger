-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A record's types may hold a computation that typing never runs: here 2^24, spelled with raw
-- eliminators, as an argument of a variable `P`. Admitting the record does not run it either: the
-- derived formation type is compared with the parameters literally (docs/kernel/signatures.md,
-- "Record declarations"); a comparison by conversion would evaluate both and run `InAParameter`
-- to the step limit.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

record InAParameter (P : ℕ → Type 0) (x : P (elim ℕ {0} (λ _. ℕ) (suc zero) (λ _ ih. elim ℕ {0} (λ _. ℕ) ih (λ _ r. suc r) ih) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero))))))))))))))))))))))))))) : Type 0 where
  f : ℕ

record InAField (P : ℕ → Type 0) : Type 0 where
  f : P (elim ℕ {0} (λ _. ℕ) (suc zero) (λ _ ih. elim ℕ {0} (λ _. ℕ) ih (λ _ r. suc r) ih) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero))))))))))))))))))))))))))
