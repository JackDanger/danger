-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- hcom through a constructor with two independent fields: each is composed by plain hcom at ITS OWN type.
-- Conversion does not compare the type a stuck hcom carries, so at variable types a second field composed at
-- the first field's type shows in normal forms only; at a Π type it shows in the verdict.
data Pr (A : Type 0) (B : Type 0) : Type 0 where
  mk : A → B → Pr A B

second : (A X Y : Type 0) (a : A) (f : X → Y) (Q : Pr A (X → Y) → Type 0)
  → Q (hcom 0 1 (Pr A (X → Y)) [] (mk a f)) → Q (mk (hcom 0 1 A [] a) (λ x. hcom 0 1 Y [] (f x)))
second = λ A X Y a f Q x. x
