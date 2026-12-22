-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- coe r s (z. X ps(z) ē(z)) t is fcoe r s (z. X ps(s) (mcoe z⇝s ē(z))) (tcoe r s (z. X ps(z))
-- ⟨ē(r)⟩ t): the outer line carries the index at stage z the REST of the way, z⇝s (Cavallo–Harper
-- Fig. 8; docs/kernel/kan-data.md "Coercion"). At z = s that is ē(s), the type the coercion must
-- land in; moved r⇝s instead it would not even be well typed. The right-hand side is written out
-- from the paper's rule; t is a variable so that nothing computes further.

data Fam (A : Type 0) : (x : A) → Type 0 where
  mk : (a : A) → Fam A a

fcoeOfTcoe : (P : 𝕀 → Type 0) (e : (z : 𝕀) → P z) (t : Fam (P 0) (e 0))
  → Path (Fam (P 1) (e 1))
      (coe 0 1 (z. Fam (P z) (e z)) t)
      (fcoe 0 1 (z. Fam (P 1) (coe z 1 (w. P w) (e z))) (tcoe 0 1 (z. Fam (P z)) ⟨e 0⟩ t))
fcoeOfTcoe = λ P e t. ⟨_⟩ coe 0 1 (z. Fam (P z) (e z)) t
