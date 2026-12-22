-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A fixity a `mod _` block declares for an operator-named PARAMETER holds inside the block
-- (docs/elaborator/s2-lexing-layout-mixfix.md, refinement (6)) — the telescope's later parameters
-- included: the law over `◌·◌` below is read with the block's `infixl 7 ◌·◌`. An inner block
-- binding its own operator `◌∘◌` with another fixity reads ITS telescope with that one, and the
-- outer `◌·◌` its telescope mentions with the outer block's. An inner block may not RE-BIND `◌·◌` itself
-- (`tests::scope::binders_beside_module_parameters_are_fresh`).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mod _ (A : Type 0) (◌·◌ : A → A → A) (assoc : (x y z : A) → Id A (x · y · z) (x · (y · z))) where
  infixl 7 ◌·◌

  -- the law as the block reads it: left-nested on the left
  abbrev reassoc : (x y z : A) → Id A ((x · y) · z) (x · (y · z))
  reassoc = assoc

  abbrev mul : A → A → A
  mul x y = x · y

  mod _ (outer : (x y z : A) → Id A (x · y · z) ((x · y) · z)) (◌∘◌ : A → A → A) (rassoc : (x y z : A) → Id A (x ∘ y ∘ z) ((x ∘ y) ∘ z)) where
    infixr 7 ◌∘◌

    -- `outer` mentions the OUTER operator and is read with the outer block's `infixl` (stated
    -- through `mul` so that the check does not itself depend on a fixity); `rassoc` mentions
    -- the inner block's `◌∘◌`, read with its `infixr`; `inBody` uses the outer one here too
    abbrev useOuter : (x y z : A) → Id A (mul (mul x y) z) (mul (mul x y) z)
    useOuter = outer
    abbrev inBody : (x y z : A) → Id A (x · y · z) ((x · y) · z)
    inBody x y z = refl
    abbrev rereassoc : (x y z : A) → Id A (x ∘ (y ∘ z)) ((x ∘ y) ∘ z)
    rereassoc = rassoc
