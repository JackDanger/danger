-- expect: accept
-- nf: pair
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An `elim x [ … ]` on a named variable is a LOCAL eliminator (docs/elaborator/s4 §4.10, as
-- built): its methods close over the enclosing context as it stands — here over r = g m, the clause's
-- hypothesis for m — and `(k → hk)` names THIS eliminator's result at k, which re-enters
-- those methods with the same r. So g (suc m) ≡ suc (g m) for every m, and g 2 = 2. It is NOT a
-- further split of g: reading hk as "g (suc k)" would give g 2 = 1, and that function is g'
-- below, written as clauses (where nested patterns re-bind the hypothesis per case). Pinned so
-- the semantics is tested, not just described. (`g m` written inside the case is
-- refused, reject/clauses/ACallNamesTheScrutineeInACaseBesideOneThatNamesItsHypothesis.antt.)
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub record Pair : Type 0 where
  pub fst : ℕ
  pub snd : ℕ

abbrev g : ℕ → ℕ
g zero = zero
g (suc m) = let r = g m in elim m [ zero ↦ suc r | suc (k → hk) ↦ hk ]

abbrev g' : ℕ → ℕ
g' zero = zero
g' (suc zero) = suc (g' zero)
g' (suc (suc k)) = g' (suc k)

abbrev pair : Pair
pair = record { fst = g (suc (suc zero)); snd = g' (suc (suc zero)) }
