-- expect: accept
-- nf: twice
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §1.4 verbatim, the circle: a path constructor written with its
-- dimension and boundary system, `loop²` by an `elim` λ whose path case binds the dimension
-- and is checked against S¹ [ i = 0 ↦ base | i = 1 ↦ base ] (loop's boundary read through the
-- base case), the unapplied path constructor `loop` η-expanded against ◌∙◌'s path arguments
-- (§2.2), and the recursor recS¹ (docs/elaborator/s4 §4.9–§4.10; docs/kernel/hits.md). The
-- truncation and the set quotient of §1.4 are held back.
--   The pinned normal form is `loop²` along `loop`: the path case's body `(loop ∙ loop) i`
-- with ◌∙◌ unfolded as written below — an hcom at S¹, which, S¹ having a path constructor, is
-- the formal composite fhcom: a value whatever its cap and tubes (docs/kernel/hits.md "Kan
-- operations"; kan-data.md "Composition"); the eliminator, not hcom, computes through it.
abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = PathP (λ _. A) a b         -- an implicit given by name; a path constructor's  base ≡ base
                                             --   is literally (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

infixr 30 ◌∙◌
abbrev ◌∙◌ {ℓ} : {A : Type ℓ} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
◌∙◌ {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]   -- a path constructor: its dimensions, then its boundary
                                                        --   as a system; equivalently  loop : base ≡ base  (§1.6)

abbrev loop² : S¹ → S¹
loop² = elim
  [ base   ↦ base
  | loop i ↦ (loop ∙ loop) i ]      -- a path case binds its dimension; the body is checked against
                                    --   S¹ [ i = 0 ↦ base | i = 1 ↦ base ] — loop's boundary read through
                                    --   the base case
abbrev recS¹ {ℓ} : {B : Type ℓ} (b : B) (l : b ≡ b) → S¹ → B
recS¹ b l = elim [ base ↦ b | loop i ↦ l i ]

abbrev twice : base ≡ base
twice = λ i. loop² (loop i)
