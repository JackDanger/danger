-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A path constructor in the INDEXED sort of a mixed mutual declaration (the Tree | Forest of
-- fixtures/accept/indexed-families/TreeForest.core.antt) whose faces are a point constructor applied to
-- recursive arguments of BOTH sorts: the dependent reading of the face uses the other sort's
-- motive for tᴰ (docs/kernel/eliminators.md: one motive per sort, "sharing motives and methods
-- across the sorts"; the dependent boundary interpretation reads recursive variables as their
-- hypotheses). `E` ascribes elim Forest its hand-written type — two motives, four methods, m3 a
-- dependent path over fpath between m2's values — so the file checks only if the kernel derives
-- exactly that; fpath-β pins ι on the path constructor.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Tree (A : Type 0) : Type 0 | Forest : ℕ → Type 0 where
  node  : A → (n : ℕ) → Forest A n → Tree A
  fnil  : Forest A zero
  fcons : (n : ℕ) → Tree A → Forest A n → Forest A (suc n)
  fpath : (n : ℕ) → (t : Tree A) → (f : Forest A n) → (i : 𝕀) → Forest A (suc n) [i = 0 ↦ fcons n t f | i = 1 ↦ fcons n t f]

E : (A : Type 0) (P0 : Tree A → Type 0) (P1 : (n : ℕ) → Forest A n → Type 0)
  → (m0 : (a : A) (n : ℕ) (f : Forest A n) → P1 n f → P0 (node a n f))
  → (m1 : P1 zero fnil)
  → (m2 : (n : ℕ) (t : Tree A) (td : P0 t) (f : Forest A n) (fd : P1 n f) → P1 (suc n) (fcons n t f))
  → (m3 : (n : ℕ) (t : Tree A) (td : P0 t) (f : Forest A n) (fd : P1 n f)
          → PathP (i. P1 (suc n) (fpath A n t f i)) (m2 n t td f fd) (m2 n t td f fd))
  → (n : ℕ) (f : Forest A n) → P1 n f
E = λ A. elim Forest {0} A

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ _ k. suc k) m

fsize : (A : Type 0) (n : ℕ) → Forest A n → ℕ
fsize = λ A n f. elim Forest {0} A (λ _. ℕ) (λ _ _. ℕ)
  (λ a n f sf. suc sf) zero (λ n t st f sf. add st sf) (λ n t st f sf. ⟨_⟩ add st sf) n f

fpath-β : (A : Type 0) (n : ℕ) (t : Tree A) (f : Forest A n) (i : 𝕀)
        → Path ℕ (fsize A (suc n) (fpath A n t f i)) (fsize A (suc n) (fcons n t f))
fpath-β = λ A n t f (i : 𝕀). ⟨_⟩ fsize A (suc n) (fpath A n t f i)
