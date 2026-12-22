-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Index equations between types, where a variable is solved by a type former or by a neutral type; and one (`g`)
-- whose side is a function of a type (matches §7).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Eq {A : Type 0} (x : A) : A → Type 0 where
  rf : Eq x x

data E : ℕ → ℕ → Type 0 where
  c : (m : ℕ) → E m m

data ET : Type 0 → Type 0 → Type 1 where
  et : (A : Type 0) → ET A A

abbrev f : (A B : Type 0) → ET A (B → B) → A
f A B (et C) = λ x. x

p1 : Eq (f (ℕ → ℕ) ℕ (et _) zero) zero
p1 = rf

abbrev g : (m : ℕ) (B : Type 0) (G : Type 0 → ℕ) → E m (G B) → ℕ
g m B G (c k) = suc k

p2 : (B : Type 0) (G : Type 0 → ℕ) → Eq (g (G B) B G (c _)) (suc (G B))
p2 B G = rf

abbrev h : (A : Type 0) (n : ℕ) (P : ℕ → Type 0) → ET A (P n) → A → P n
h A n P (et C) a = a

p3 : (a : ℕ) → Eq (h ℕ zero (λ _. ℕ) (et _) a) a
p3 a = rf

data W : Type 0 → Type 1 where
  w : (B : Type 0) → W (B → B)

abbrev k : (A : Type 0) → W A → A
k A (w B) = λ x. x

p4 : Eq (k (ℕ → ℕ) (w ℕ) zero) zero
p4 = rf
