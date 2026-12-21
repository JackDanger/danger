-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A definition used at level arguments is its body with those levels put for its parameters
-- (docs/kernel/theory.md, row Δ1). Asked of an fcoe written in a definition's body: its line and its argument
-- (docs/kernel/theory-data.md, row N5). The ends are variables, so it does not compute.

data Fam {u} (A : Type u) (B : A → Type u) : (x : A) → (y : B x) → Type u where
  mk : (a : A) (b : B a) → Fam A B a b

viaFcoe {u} : (B : Type u → Type (u + 1)) (r s : 𝕀) (e : 𝕀 → Type u) (g : (z : 𝕀) → B (e z))
  (t : (X : Type (u + 1)) → Fam {u + 1} (Type u) B (e r) (g r)) → Fam {u + 1} (Type u) B (e s) (g s)
viaFcoe = λ B (r s : 𝕀) e g t. fcoe r s (z. Fam {u + 1} (Type u) B (e z) (g z)) (t (Type u))

sameFcoe : (B : Type 5 → Type 6) (r s : 𝕀) (e : 𝕀 → Type 5) (g : (z : 𝕀) → B (e z))
  (t : (X : Type 6) → Fam {6} (Type 5) B (e r) (g r)) →
  Path (Fam {6} (Type 5) B (e s) (g s)) (viaFcoe {5} B r s e g t)
    (fcoe r s (z. Fam {6} (Type 5) B (e z) (g z)) (t (Type 5)))
sameFcoe = λ B (r s : 𝕀) e g t. ⟨_⟩ fcoe r s (z. Fam {6} (Type 5) B (e z) (g z)) (t (Type 5))
