-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Course-of-values recursion (matches §11.7) at an INDEXED family: `Y.Below`/
-- `Y.below`/`Y.rec_below` are derived for indexed families too (§6.7: the motive ranges over the
-- index telescope, `Vec.Below {κ} A P n v`), so a match on one binds the memo like a plain type's
-- and a call two constructors deep goes through it — the memo's component is the function at the
-- descendant's OWN indices (`vhalf rest` at `rest : Vec A n`, two below `Vec A (suc (suc n))`).
-- A rule-2 node (the index a variable of the function), a two-index family (`◌≤◌`), a rule-3
-- ROOT (the signature's index `id n` is not a variable), an inner call through the hypothesis
-- beside the memo call (`alt`), a later argument typed over the index (`g`), and an infinitary
-- descendant (`depth`). Still refused,
-- as one constructor deep: the index matched by its OWN pattern in every clause (its column then
-- split before the vector) with the call deep at the vector only (`f {n = suc (suc n)} (vcons x (vcons y rest)) = … f rest`), whose
-- re-bound field the memo's component would take (matches §11.5).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev vhalf : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vhalf vnil = zero
vhalf (vcons x vnil) = zero
vhalf (vcons x (vcons y rest)) = suc (vhalf rest)

infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : {n : ℕ} → zero ≤ n
  s≤s : {m n : ℕ} → m ≤ n → suc m ≤ suc n

abbrev half≤ : {m n : ℕ} → m ≤ n → ℕ
half≤ z≤ = zero
half≤ (s≤s z≤) = zero
half≤ (s≤s (s≤s p)) = suc (half≤ p)

abbrev id : ℕ → ℕ
id n = n

abbrev vh3 : {A : Type 0} {n : ℕ} → Vec A (id n) → ℕ
vh3 vnil = zero
vh3 (vcons x vnil) = zero
vh3 (vcons x (vcons y rest)) = suc (vh3 rest)

-- a later argument typed over the index, re-bound after the memo at the refined index
data P : ℕ → Type 0 where
  pz : P zero
  ps : {n : ℕ} → P n → P (suc n)

abbrev g : {A : Type 0} {n : ℕ} → Vec A n → P n → ℕ
g vnil pz = zero
g (vcons x vnil) (ps pz) = zero
g (vcons x (vcons y rest)) (ps (ps q)) = suc (g rest q)

abbrev p5 : P (suc (suc (suc (suc (suc zero)))))
p5 = ps (ps (ps (ps (ps pz))))

-- an INFINITARY descendant beneath an indexed memo node: the memo's component for `olim g` is
-- a function of g's argument, applied as written (`depth (g zero)`)
data O : ℕ → Type 0 where
  oz : O zero
  os : {n : ℕ} → O n → O (suc n)
  olim : {n : ℕ} → (ℕ → O n) → O (suc n)

abbrev depth : {n : ℕ} → O n → ℕ
depth oz = zero
depth (os oz) = suc zero
depth (os (os o)) = suc (suc (depth o))
depth (os (olim g)) = suc (depth (g zero))
depth (olim g) = depth (g (suc zero))

abbrev o3 : O (suc (suc (suc zero)))
o3 = os (olim (λ k. os oz))

abbrev alt : {A : Type 0} {n : ℕ} → ℕ → Vec A n → ℕ
alt acc vnil = acc
alt acc (vcons x vnil) = suc acc
alt acc (vcons x (vcons y rest)) = alt (alt acc rest) (vcons y rest)

abbrev v5 : Vec ℕ (suc (suc (suc (suc (suc zero)))))
v5 = vcons zero (vcons zero (vcons zero (vcons zero (vcons zero vnil))))

abbrev le3 : suc (suc (suc zero)) ≤ suc (suc (suc (suc zero)))
le3 = s≤s (s≤s (s≤s z≤))

-- 2 + 1 + 2 + 5 (alt acc at length 5: acc+5) + 2 + 2 (depth o3 = suc (depth (os oz)) = 2)
abbrev results : ℕ
results = vhalf v5 + half≤ le3 + vh3 {n = suc (suc (suc (suc (suc zero))))} v5 + alt zero v5 + g v5 p5 + depth o3
