-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two stuck vproj, or two stuck cap, of one principal are compared by what they carry of its type too,
-- each part where it lives: A and e under i = 0, a tube under its face. Off the face the parts need not agree.
-- `vprojs`: the types are P 0 and P i and the equivalences E 0 and E i, equal under i = 0 and different off it.
-- `caps`: the tubes run along P 0 and P j, equal under j = 0 and different off it.

vprojs : (B : Type 0) (P : (z : 𝕀) → Type 0) (E : (z : 𝕀) → Equiv {0} (P z) B) (i : 𝕀)
         (t : V i (P 0) B (E 0)) (Q : B → Type 0)
       → Q (vproj i (P 0) B (E 0) t) → Q (vproj i (P i) B (E i) t)
vprojs = λ B P E (i : 𝕀) t Q q. q

caps : (A B : Type 0) (P : (w : 𝕀) → Path (Type 0) A B) (j : 𝕀)
       (t : hcom 0 1 (Type 0) [j = 0 ↦ z. (P 0) @ z] A) (Q : A → Type 0)
     → Q (cap 0 1 A [j = 0 ↦ z. (P 0) @ z] t) → Q (cap 0 1 A [j = 0 ↦ z. (P j) @ z] t)
caps = λ A B P (j : 𝕀) t Q q. q
