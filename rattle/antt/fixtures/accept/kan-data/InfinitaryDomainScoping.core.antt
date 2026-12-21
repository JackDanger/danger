-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Scoping of an infinitary DOMAIN that mentions an earlier external field across an intervening
-- recursive field and a later external of the same type: mk : (a : A) → D → (a' : A) → (B a → D) → D.
-- docs/kernel/signatures.md R1 (an infinitary domain is checked in Γ_P extended by the EARLIER
-- external fields) and eliminators.md (the method takes each field and, after a recursive field, its
-- hypothesis over the same domain): `e`'s declared method type says f's domain is B a — not B a' —
-- and its hypothesis is (y : B a) → P (f y), and is checked by conversion against the derived
-- eliminator type. `coeD` only pins that coercion through this interleaved telescope is accepted.
data D (A : Type 0) (B : A → Type 0) : Type 0 where
  base : D A B
  mk : (a : A) → D A B → (a' : A) → (B a → D A B) → D A B

e : (A : Type 0) (B : A → Type 0) (P : D A B → Type 0) → P base
  → ((a : A) (r : D A B) (rh : P r) (a' : A) (f : B a → D A B) (fh : (y : B a) → P (f y)) → P (mk a r a' f))
  → (x : D A B) → P x
e = λ A B P pb pm x. elim D {0} A B P pb pm x

coeD : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (a a' : A 0) (f : B 0 a → D (A 0) (B 0)) → D (A 1) (B 1)
coeD = λ A B a a' f. coe 0 1 (z. D (A z) (B z)) (mk a base a' f)
