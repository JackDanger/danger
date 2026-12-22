-- expect: accept
-- nf: kept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`vfilterLen` names its scrutinee and writes its motive, `elim v as (λ _ _. (k : ℕ) × Vec A
-- k)`: matches §12.2. docs/surface-syntax.md §1.3 changes with it. Where the words below tell how such a match is compiled, they tell of
-- an earlier compiler.)
-- docs/surface-syntax.md §1.3 verbatim, "the motive rule doing an auxiliary definition's work",
-- as far as today's elaborator takes the page's words: Vec with a parameter left of the colon and
-- an index right of it and a constructor implicit {n}; `vhead`/`vtail`, whose index `suc n` is
-- not a variable, so an equation on it is inserted, the [] case is impossible and omitted and
-- the ∷ case solves it (§2.3 rule 3, Q4; matches §7.4); `vfilterLen` matching on
-- `p x` mid-definition with a constant motive into a Σ-type built by ×, tuples and .0/.1
-- (matches §12.3); ∷'s fixity line, which the page has in §1.2, is repeated. ◌++ᵥ◌ and `vlast` of §1.3 are held back.
--   The pinned normal form filters a three-element vector by `not`: the pair of the count and
-- the kept elements, a Σ printed as the kernel's record with fields 0 and 1, the last ∷ printed
-- with its solved length first.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

infixr 5 ◌∷◌
data Vec {ℓ} (A : Type ℓ) : ℕ → Type ℓ where     -- left of the colon: parameters; right: indices
  []  : Vec A zero
  ◌∷◌ : {n : ℕ} → A → Vec A n → Vec A (suc n)    -- a constructor implicit: a real field, determined by the target

abbrev vhead {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → A
vhead (x ∷ xs) = x                 -- the index  suc n  is not a variable, so an equation on it is inserted:
                                   --   the [] case would need zero = suc n and is impossible (omitted);
                                   --   the ∷ case solves m := n.  explain vhead  shows the equations (§2.3, Q4)
abbrev vtail {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → Vec A n
vtail (x ∷ xs) = xs

abbrev vfilterLen {ℓ} : {A : Type ℓ} {n : ℕ} (p : A → Bool) (xs : Vec A n) → (k : ℕ) × Vec A k
vfilterLen {A = A} p v = elim v as (λ _ _. (k : ℕ) × Vec A k)
  [ []           ↦ (zero , [])
  | x ∷ (xs → r) ↦ elim (p x)      -- match on p x mid-definition; the goal does not mention it, so the
      [ true  ↦ (suc r.0 , x ∷ r.1)          -- motive is constant — stated, not guessed
      | false ↦ r ] ]

abbrev not : Bool → Bool
not = elim [ true ↦ false | false ↦ true ]

abbrev kept : (k : ℕ) × Vec Bool k
kept = vfilterLen not (vtail (vhead (false ∷ []) ∷ false ∷ true ∷ false ∷ []))
