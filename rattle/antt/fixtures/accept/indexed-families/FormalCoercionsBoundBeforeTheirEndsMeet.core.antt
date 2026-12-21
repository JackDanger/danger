-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `fcoe 0 s …` is a value and `tcoe 0 s … v` on a variable is stuck while s is a variable; at s = 0 each is its argument (docs/kernel/kan-data.md,
-- "Values of a sort", "Coercion"). Written directly under the face, a checker that evaluates the text again there never restricts the VALUE it made at
-- the generic s. Here the value is made first (bound by a let; standing in the type of a variable) and restricted afterward.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : (n : ℕ) → Type 0 where
  vnil : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

fcoeByLet : (A : Type 0) → (n : (i : 𝕀) → ℕ) → (v : Vec A (n 0)) → (s : 𝕀) → Sub (Vec A (n s)) [s = 0 ↦ v]
fcoeByLet = λ A n v (s : 𝕀). let y : Vec A (n s) = fcoe 0 s (z. Vec A (n z)) v in in_s y

tcoeByLet : (A : (i : 𝕀) → Type 0) → (m : ℕ) → (v : Vec (A 0) m) → (s : 𝕀) → Sub (Vec (A s) m) [s = 0 ↦ v]
tcoeByLet = λ A m v (s : 𝕀). let y : Vec (A s) m = tcoe 0 s (z. Vec (A z)) ⟨m⟩ v in in_s y

tcoeByType : (A : (i : 𝕀) → Type 0) → (m : ℕ) → (v : Vec (A 0) m) → (s : 𝕀) → (Q : Vec (A s) m → Type 0) → Q (tcoe 0 s (z. Vec (A z)) ⟨m⟩ v) → [s = 0] → Q v
tcoeByType = λ A m v (s : 𝕀) Q q. λ [s = 0]. q
