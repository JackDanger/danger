-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An INFINITARY field's hypothesis beneath a path-constructor pattern, with a later argument the
-- cube would owe: the structural call `fw (loop i) (x1 zero) (suc acc)` resolves through it, at the
-- field's own argument first and then the later argument, under `loop i` exactly as under `base`
-- (matches §14).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data WB : Type 0 where
  leaf : WB
  sup : Bool → (ℕ → WB) → WB

abbrev fw : S¹ → WB → ℕ → ℕ
fw base leaf acc = acc
fw base (sup b x1) acc = fw base (x1 zero) (suc acc)
fw (loop i) leaf acc = acc
fw (loop i) (sup b x1) acc = fw (loop i) (x1 zero) (suc acc)

abbrev probe : (i : 𝕀) → ℕ
probe i = fw (loop i) (sup true (λ n. sup false (λ m. leaf))) (fw (loop i) (sup true (λ n. leaf)) zero)
