-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A partial element on φ ∨ ψ ∨ χ is used under that cofibration (docs/kernel/theory.md, J5).
-- Twin of reject/cubical/PartialElementUsedUnderAThirdDisjunct.core.antt.

good : (φ ψ χ : 𝔽) (A : Type 0) → ([φ ∨ ψ ∨ χ] → A) → [φ ∨ ψ ∨ χ] → A
good = λ (φ ψ χ : 𝔽) A u. λ [φ ∨ ψ ∨ χ]. u *
