-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The textbook statements around ua e := ⟨i⟩ V i A B e, over abstract A, B, e (docs/kernel/
-- universe.md "V types", "Coercion at V"; accept/universe/Ua.core.antt has ua itself, vproj β and η):
--  * uaPath: the path OVER the ua line from a to e.0 a is ⟨i⟩ vin i A B e a (e.0 a) — a PathP whose
--    endpoint checks are vin's faces, r=0 ⊢ vin r A B e u v ≡ u and r=1 ⊢ vin r A B e u v ≡ v;
--  * uaβ as a PATH: transport along ua e is coe 0 1 (x. B) (e.0 a) definitionally (the redtt
--    filler the kernel adopts), and ⟨i⟩ coe i 1 (x. B) (e.0 a) connects that to e.0 a by coe 1 1
--    ≡ id; the path is the honest statement because "Neither makes uaβ definitional — coe along
--    the constant line _.B is not the identity (no regularity)";
--  * trPath: transporting a Path A a0 a1 along ua — coe at a line of PATH types over the V line,
--    which goes through the path rule (docs/kernel/cubical.md "Per-former rules": a com in the V
--    line with the transported endpoints as tube) and so through both coe and hcom at V; applied
--    in the middle it yields an element of B (trPathAt);
--  * Sq: a square of types with the ua line on two of its sides, as a formal composite 0 ⇝ j in
--    the universe whose cap is the point ua e @ i of the line (so its j = 0 side is the ua line in
--    i) and whose tubes are the ua line itself on i = 0 and the constant B on i = 1 — the cap/tube
--    agreement premise (universe.md "Formal composite types": A : Type ℓ [φ ↦ B[r/i]]) is
--    V 0 A B e ≡ A and B ≡ B.

ua : (A B : Type 0) → Equiv {0} A B → Path (Type 0) A B
ua = λ A B e. ⟨i⟩ V i A B e
transport : (A B : Type 0) → Path (Type 0) A B → A → B
transport = λ A B p a. coe 0 1 (x. p @ x) a
-- the path over ua e from a to e.0 a
uaPath : (A B : Type 0) (e : Equiv {0} A B) (a : A) → PathP (i. V i A B e) a (e.0 a)
uaPath = λ A B e a. ⟨i⟩ vin i A B e a (e.0 a)
-- uaβ up to a path
uaβ : (A B : Type 0) (e : Equiv {0} A B) (a : A) → Path B (transport A B (ua A B e) a) (e.0 a)
uaβ = λ A B e a. ⟨i⟩ coe i 1 (x. B) (e.0 a)
-- transporting a path a0 = a1 in A along ua gives a path in B between the transports
trPath : (A B : Type 0) (e : Equiv {0} A B) (a0 a1 : A) (p : Path A a0 a1)
       → Path B (transport A B (ua A B e) a0) (transport A B (ua A B e) a1)
trPath = λ A B e a0 a1 p. coe 0 1 (x. Path (V x A B e) (coe 0 x (y. V y A B e) a0) (coe 0 x (y. V y A B e) a1)) p
-- at x = 1 the type is Path B _ _, so the transported path applied at a dimension j is an element of B
trPathAt : (A B : Type 0) (e : Equiv {0} A B) (a0 a1 : A) (p : Path A a0 a1) (j : 𝕀) → B
trPathAt = λ A B e a0 a1 p (j : 𝕀). trPath A B e a0 a1 p @ j
-- a square in the universe with the ua line on two sides, as a formal composite of types
Sq : (A B : Type 0) (e : Equiv {0} A B) (i j : 𝕀) → Type 0
Sq = λ A B e (i j : 𝕀). hcom 0 j (Type 0) [i = 0 ↦ z. V z A B e | i = 1 ↦ z. B] (ua A B e @ i)
