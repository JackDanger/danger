-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The final zonk's hereditary β with binders in play: `?f := λ G q h z. h z` is met folded in a
-- `let`'s synthesized type and applied BEYOND its telescope to a λ whose body mentions an outer
-- variable and the Π-bound `w`, then to `w`; `(w : Unit) → P (?f G (λ y. G y w) w)` must zonk
-- to `(w : Unit) → P (G w w)` with every index right (elab/termmap.rs).
data Unit : Type 0 where
  tt : Unit

data P (u : Unit) : Type 0 where
  mk : P u

abbrev K : (G : Unit → Unit → Unit) {f : (Unit → Unit → Unit) → (Unit → Unit) → Unit → Unit} → ((q : Unit → Unit → Unit) (h : Unit → Unit) (z : Unit) → P (f q h z)) → ((w : Unit) → P (f G (λ y. G y w) w))
K G g = λ w. g G (λ y. G y w) w

abbrev arg : (q : Unit → Unit → Unit) (h : Unit → Unit) (z : Unit) → P (h z)
arg q h z = mk

abbrev test : (G : Unit → Unit → Unit) → Unit → Unit
test G u = let v = K G arg in u

abbrev c2 : Unit → Unit → Unit
c2 a b = b

abbrev «use» : P tt
«use» = let v = K c2 arg in v tt
