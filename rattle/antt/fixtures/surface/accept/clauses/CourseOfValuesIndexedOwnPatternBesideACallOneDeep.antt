-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- accept/clauses/CourseOfValuesIndexedOwnPattern with a second call, which writes a constructor form at the vector. The index is matched by its OWN pattern in every
-- clause, so its column is split before the vector. Both calls leave `{n}` out, and the clause as written decides it as `n` and as `suc n`: so each call descends
-- on the index too, as it would with the implicit written (matches §11.2, §11.8).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev pick : ℕ → ℕ → ℕ
pick a b = a

abbrev fr : {A : Type 0} {n : ℕ} → Vec A n → ℕ
fr {n = zero} vnil = zero
fr {n = suc zero} (vcons x vnil) = zero
fr {n = suc (suc n)} (vcons x (vcons y rest)) = suc (pick (fr rest) (fr (vcons y rest)))
