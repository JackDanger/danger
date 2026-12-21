-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The frames that the evaluator builds (docs/soundness-ledger.md, I6): coe at a line of path types, applied. The evaluator builds p @ i with the line's ends at 0. On the right side the path that is coerced is η-expanded, and its p @ x takes the ends from the type of p.
-- (It has no false twin: no text writes other ends after the dimension.)

row : (A : 𝕀 → Type 0) (a b : (z : 𝕀) → A z) (p : Path (A 0) (a 0) (b 0)) (i : 𝕀) →
  Path (A 1) ((coe 0 1 (z. Path (A z) (a z) (b z)) p) @ i)
    ((coe 0 1 (z. Path (A z) (a z) (b z)) (⟨x⟩ p @ x)) @ i)
row = λ A a b p (i : 𝕀). ⟨_⟩ (coe 0 1 (z. Path (A z) (a z) (b z)) p) @ i
