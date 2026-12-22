-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The honest twin of reject/indexed-families/DependentIndexTelescope.core.antt: an index telescope
-- whose second entry DEPENDS on the first, At : (n : ℕ) → Fin n → Type 0 (docs/kernel/
-- signatures.md: Δ is an ambient TELESCOPE over the parameters, each index term checked at its
-- type "instantiated at the parameters and the earlier terms"). Constructor targets instantiate
-- both indices, the second at a term whose type mentions the first; the eliminator's motive binds
-- both (docs/kernel/eliminators.md: P_X : (δ : Δ) → X ps δ → Type κ) and takes both before the
-- scrutinee. toℕ folds an At; two-β pins a closed fold by a reflexivity path; `all` eliminates a
-- Fin with a motive over both of At's indices.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Fin : ℕ → Type 0 where
  fzero : (n : ℕ) → Fin (suc n)
  fsuc  : (n : ℕ) → Fin n → Fin (suc n)

data At : (n : ℕ) → Fin n → Type 0 where
  atZero : (n : ℕ) → At (suc n) (fzero n)
  atSuc  : (n : ℕ) → (i : Fin n) → At n i → At (suc n) (fsuc n i)

toℕ : (n : ℕ) (i : Fin n) → At n i → ℕ
toℕ = λ n i a. elim At {0} (λ _ _ _. ℕ) (λ _. zero) (λ n i a ih. suc ih) n i a

two : ℕ
two = toℕ (suc (suc (suc zero))) (fsuc (suc (suc zero)) (fsuc (suc zero) (fzero zero)))
        (atSuc (suc (suc zero)) (fsuc (suc zero) (fzero zero))
          (atSuc (suc zero) (fzero zero) (atZero zero)))

two-β : Path ℕ two (suc (suc zero))
two-β = ⟨_⟩ suc (suc zero)

-- every Fin is "At" itself: by induction on Fin with the motive over both indices
all : (n : ℕ) (i : Fin n) → At n i
all = λ n i. elim Fin {0} (λ n i. At n i) (λ n. atZero n) (λ n i ih. atSuc n i ih) n i
