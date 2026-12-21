-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An omitted level argument is a level metavariable, solved only when some comparison forces it
-- (s5 §5.5; principle 1: forced solutions only, never a default). Here one does: checking the
-- written type argument `ℕ` against `Type ?ℓ` compares `Type 0` with `Type ?ℓ`, which solves
-- ?ℓ := 0 (s5 §5.9), and the zonked `id {0} ℕ (suc zero)` is admitted by the kernel. (Before the
-- unification core this file lived under reject/ as UnsolvedLevel, pinning the reporting path.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev id {ℓ} : (A : Type ℓ) → A → A
id A x = x

abbrev two : ℕ
two = id ℕ (suc zero)
