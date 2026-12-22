-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- tcoe r s (z. X ps(z)) through fcoe r' s' (y. X ps(r) ē(y)) v is fcoe r' s' (y. X ps(s) (mcoe
-- r⇝s ē(y))) (tcoe r s … ⟨ē(r')⟩ v): the index line is moved pointwise (Cavallo–Harper Lemma 6.8,
-- not Fig. 8's misprint; docs/kernel/kan-data.md "Coercion"). Unmoved, the line's indices would
-- be elements of P 0 in a family over P 1. The right-hand side is written out from the lemma; v
-- is a variable.

data Fam (A : Type 0) : (x : A) → Type 0 where
  mk : (a : A) → Fam A a

throughFcoe : (P : 𝕀 → Type 0) (e₀ e₁ : P 0) (q : Path (P 0) e₀ e₁) (v : Fam (P 0) e₀)
  → Path (Fam (P 1) (coe 0 1 (z. P z) e₁))
      (tcoe 0 1 (z. Fam (P z)) ⟨e₁⟩ (fcoe 0 1 (y. Fam (P 0) (q @ y)) v))
      (fcoe 0 1 (y. Fam (P 1) (coe 0 1 (z. P z) (q @ y))) (tcoe 0 1 (z. Fam (P z)) ⟨e₀⟩ v))
throughFcoe = λ P e₀ e₁ q v. ⟨_⟩ tcoe 0 1 (z. Fam (P z)) ⟨e₁⟩ (fcoe 0 1 (y. Fam (P 0) (q @ y)) v)
