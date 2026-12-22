-- expect: accept
-- nf: viaVec
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- With a WRITTEN motive an `elim` does not read its scrutinee's indices (the motive is the
-- user's), so an index that is still a metavariable at the `elim` and is fixed later in the same
-- declaration — here the implicit length of a λ's argument, fixed by the NEXT argument of the
-- higher-order function the λ is passed to — elaborates; without `as` the same program is the
-- located refusal of reject/clauses/ElimScrutineeTypeUndetermined.antt, since the generated
-- motive and the index equations need the index where the `elim` stands.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev onV : {n : ℕ} → (Vec ℕ n → ℕ) → Vec ℕ n → ℕ
onV f xs = f xs

abbrev viaVec : ℕ
viaVec = onV (λ xs. elim xs as (λ i x. ℕ) [ vnil ↦ zero | vcons y (ys → h) ↦ suc (suc h) ]) (vcons zero (vcons zero vnil))

data AtN : ℕ → Type 0 where
  hereN : (v : ℕ) → AtN v

abbrev app2 : {v : ℕ} → (AtN v → ℕ) → AtN v → ℕ
app2 f a = f a

abbrev viaApp : ℕ
viaApp = app2 (λ a. elim a as (λ i x. ℕ) [ hereN v ↦ suc v ]) (hereN (suc zero))

abbrev underBinder : (n : ℕ) → AtN n → ℕ
underBinder n w = app2 (λ a. elim a as (λ i x. ℕ) [ hereN v ↦ suc v ]) w
