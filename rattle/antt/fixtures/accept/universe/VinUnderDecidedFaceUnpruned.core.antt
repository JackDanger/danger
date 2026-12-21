-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- accept/universe/Ua.core.antt's `vinOf` copied under [i = 1] as it stands. A, e and the A-component stand under
-- i = 0, which cannot hold there: dead positions, in which nothing is typed (docs/kernel/cubical.md "Dead positions":
-- typing is stable under plain copying of a term beneath a face, and nobody has to prune). Guards against a refusal
-- as DeadPosition. With `[]` written in the
-- three positions: accept/universe/VinUnderDecidedFace.core.antt.
atOne : (A B : Type 0) (e : Equiv {0} A B) (i : 𝕀) (a : A) → [i = 1] → V i A B e
atOne = λ A B e (i : 𝕀) a. λ [i = 1]. vin i A B e a (e.0 a)
