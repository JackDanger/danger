-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/kernel/sealed.md, "A reference to a sealed constant": a stuck reference is closed, so a dimension and a substitution for one leave it as it is.
-- Twin of reject/sealed/AStuckReferenceUnderADimension.core.antt.

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

symbol υf

δf : ℕ → ℕ
δf = λ n. suc (suc n)

sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]

line : Path ℕ (f zero) (f zero)
line = ⟨i⟩ f zero

end : (P : ℕ → Type 0) → P (line @ 0) → P (f zero)
end = λ P x. x

square : Path (Path ℕ (f zero) (f zero)) line line
square = ⟨j⟩ ⟨i⟩ line @ i
