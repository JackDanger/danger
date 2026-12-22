-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `cc` computes a term's parts before the term. Where the parts have spent their shares of steps and the call would be refused, it first reads the normal forms of the goal's and the
-- equations' own sides, on a share of their own, and goes through all of it again. Under `f` each side of the goal has a term that computes to a projection of `c`,
-- and throws away seven arguments, each of which computes for longer than the first stage may. (The head `f` is stuck, so the sides' head forms tell nothing.)
from Prim.Native.Nat use ℕ, zero, suc

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data E : Type 0 where
  P : ℕ → E
  Q : E

record Args : Type 0 where
  p : E
  w : ℕ

record Known : Type 0 where
  args : Args
  pre : args.p ≡ P args.w
  given : (y : ℕ) × (args.p ≡ P y)

abbrev idle : ℕ → ℕ
idle zero = zero
idle (suc n) = idle n

abbrev pick : ℕ → ℕ → ℕ
pick x _ = x

returns : (f : ℕ → ℕ) (c : Known) → f (pick (pick (pick (pick (pick (pick (pick c.given.0 (idle 200000)) (idle 200001)) (idle 200002)) (idle 200003)) (idle 200004)) (idle 200005)) (idle 200006)) ≡ f (pick (pick (pick (pick (pick (pick (pick c.args.w (idle 200010)) (idle 200011)) (idle 200012)) (idle 200013)) (idle 200014)) (idle 200015)) (idle 200016))
returns f c = cc

-- LAST OF ALL, since nothing bounds what a side takes to compute. The shares that the field `c.e` brings are what proves this goal. The side of the idle hypothesis `k` computes for longer
-- than a call may take: read before the stages had gone on those shares, it would end the call.
abbrev seq : ℕ → ℕ → ℕ
seq zero x = x
seq (suc _) x = x

record R : Type 0 where
  x : ℕ
  e : x ≡ x

after-the-fields-shares : (c : R) → seq (idle 3000000) 7 ≡ 7 → (h : ℕ → ℕ → ℕ → ℕ → ℕ) → h (idle 60000) (idle 60001) (idle 60002) (idle 60003) ≡ h (idle 61000) (idle 61001) (idle 61002) (idle 61003)
after-the-fields-shares c k h = cc
