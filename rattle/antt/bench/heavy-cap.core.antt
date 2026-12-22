-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What an agreement premise costs where the cap is heavy everywhere: the cap's term is evaluated again
-- under each tube's face, so `even (40 · 40)` is computed once per tube, twenty times. `antt check --timings` prints `t`'s steps.
data Bool : Type 0 where
  true : Bool
  false : Bool

data Nat : Type 0 where
  zero : Nat
  suc : Nat → Nat

not : Bool → Bool
not = λ b. elim Bool {0} (λ c. Bool) false true b

add : Nat → Nat → Nat
add = λ a b. elim Nat {0} (λ c. Nat) b (λ n ih. suc ih) a

mul : Nat → Nat → Nat
mul = λ a b. elim Nat {0} (λ c. Nat) zero (λ n ih. add b ih) a

even : Nat → Bool
even = λ a. elim Nat {0} (λ c. Bool) true (λ n ih. not ih) a

t : (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 : 𝕀) → Bool
t = λ (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 : 𝕀). hcom 0 1 Bool [ j1 = 0 ↦ z. true | j2 = 0 ↦ z. true | j3 = 0 ↦ z. true | j4 = 0 ↦ z. true | j5 = 0 ↦ z. true | j6 = 0 ↦ z. true | j7 = 0 ↦ z. true | j8 = 0 ↦ z. true | j9 = 0 ↦ z. true | j10 = 0 ↦ z. true | j11 = 0 ↦ z. true | j12 = 0 ↦ z. true | j13 = 0 ↦ z. true | j14 = 0 ↦ z. true | j15 = 0 ↦ z. true | j16 = 0 ↦ z. true | j17 = 0 ↦ z. true | j18 = 0 ↦ z. true | j19 = 0 ↦ z. true | j20 = 0 ↦ z. true ] (even (mul (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero))))))))))))))))))))))))))))))))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero)))))))))))))))))))))))))))))))))))))))))))
