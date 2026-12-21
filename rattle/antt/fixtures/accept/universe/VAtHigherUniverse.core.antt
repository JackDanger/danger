-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- V types one universe up: A = B = Wrap, a record in Type 1 holding a Type 0, and e the identity
-- equivalence at level 1 with its fiber contraction written out. The kernel's Equiv/IsContr/Fiber
-- are level-polymorphic prelude definitions that unfold to level-free structural records
-- (docs/kernel/universe.md "The equivalence structure"), and the V rule "states its premise
-- e : Equiv{ℓ} A B against the admitted Equiv, which unfolds" — a V type does not know its own
-- level, so for vin/vproj to be usable at level 1 the comparison of the annotation's type with the
-- expected equivalence type must succeed by that unfolding. Then ua at level 1 (uaW : Path (Type 1)
-- Wrap Wrap), transport of a wrapped type along it (which computes by "Coercion at V" and projects
-- a Type 0 back out), and hcom at the level-1 V type.

record Wrap : Type 1 where
  T : Type 0

idfun : Wrap → Wrap
idfun = λ w. w

idIsContr : (b : Wrap) → IsContr {1} (Fiber {1} Wrap Wrap idfun b)
idIsContr = λ b. record
  { 0 = record {0 = b; 1 = ⟨_⟩ b}
  ; 1 = λ fib. ⟨i⟩ record
      { 0 = hcom 1 0 Wrap [i = 0 ↦ k. fib.1 @ k | i = 1 ↦ _. b] b
      ; 1 = ⟨j⟩ hcom 1 j Wrap [i = 0 ↦ k. fib.1 @ k | i = 1 ↦ _. b] b } }

idEquivW : Equiv {1} Wrap Wrap
idEquivW = record { 0 = idfun; 1 = idIsContr }

uaW : Path (Type 1) Wrap Wrap
uaW = ⟨x⟩ V x Wrap Wrap idEquivW

data Unit : Type 0 where
  tt : Unit

w0 : Wrap
w0 = record {T = Unit}

vinW : (j : 𝕀) → V j Wrap Wrap idEquivW
vinW = λ (j : 𝕀). vin j Wrap Wrap idEquivW w0 w0

vprojW : (j : 𝕀) → Wrap
vprojW = λ (j : 𝕀). vproj j Wrap Wrap idEquivW (vinW j)

moved : Wrap
moved = coe 0 1 (x. uaW @ x) w0

MovedT : Type 0
MovedT = moved.T

-- hcom at the level-1 V type
hc : (j k : 𝕀) → V j Wrap Wrap idEquivW
hc = λ (j k : 𝕀). hcom 0 1 (V j Wrap Wrap idEquivW) [k = 0 ↦ _. vinW j] (vinW j)
