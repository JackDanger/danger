-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A chain of `open`s, each value naming the previous opened name twice. Each value is a
-- definition, elaborated once, and a use refers to it, so the chain is linear. With a copy of the value at each use it doubled at
-- every step, and these 23 ended antt for want of memory.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev fst' : ℕ → ℕ → ℕ
fst' a b = a

abbrev snd' : ℕ → ℕ → ℕ
snd' a b = b

record Ops (A : Type 0) : Type 0 where
  op : A → A → A

abbrev mk : {A : Type 0} → (A → A → A) → Ops A
mk f = record { op = f }

mod _ (m : ℕ → ℕ → ℕ) where
  open mk m use op as o0
  open mk (λ a b. o0 (o0 a b) b) use op as o1
  open mk (λ a b. o1 (o1 a b) b) use op as o2
  open mk (λ a b. o2 (o2 a b) b) use op as o3
  open mk (λ a b. o3 (o3 a b) b) use op as o4
  open mk (λ a b. o4 (o4 a b) b) use op as o5
  open mk (λ a b. o5 (o5 a b) b) use op as o6
  open mk (λ a b. o6 (o6 a b) b) use op as o7
  open mk (λ a b. o7 (o7 a b) b) use op as o8
  open mk (λ a b. o8 (o8 a b) b) use op as o9
  open mk (λ a b. o9 (o9 a b) b) use op as o10
  open mk (λ a b. o10 (o10 a b) b) use op as o11
  open mk (λ a b. o11 (o11 a b) b) use op as o12
  open mk (λ a b. o12 (o12 a b) b) use op as o13
  open mk (λ a b. o13 (o13 a b) b) use op as o14
  open mk (λ a b. o14 (o14 a b) b) use op as o15
  open mk (λ a b. o15 (o15 a b) b) use op as o16
  open mk (λ a b. o16 (o16 a b) b) use op as o17
  open mk (λ a b. o17 (o17 a b) b) use op as o18
  open mk (λ a b. o18 (o18 a b) b) use op as o19
  open mk (λ a b. o19 (o19 a b) b) use op as o20
  open mk (λ a b. o20 (o20 a b) b) use op as o21
  open mk (λ a b. o21 (o21 a b) b) use op as o22

  abbrev t : ℕ → ℕ → ℕ
  t a b = o22 a b
