-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An indexed hub-and-spokes shape (docs/kernel/hits.md) whose i = 1 face is an INFINITARY
-- recursive argument applied to an external term, f zero, with f : (k : ℕ) → Q A (add k n) — so
-- the face's type Q A (add zero n) meets the target Q A n only by computation (ι at ℕ), both when
-- the face is typed at the target's index (docs/kernel/signatures.md R4) and when its dependent
-- reading fᴰ zero : P (add zero n) (f zero) is placed as the endpoint of the method's PathP over
-- i. P n (spoke … i) (docs/kernel/eliminators.md: an infinitary field's hypothesis is a function,
-- and "application [is read] homomorphically"). `E` ascribes the derived eliminator its
-- hand-written type; toN uses it, spoke-β pins ι on spoke, and got-one pins a closed fold.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ _ ih. suc ih) m

data Q (A : Type 0) : ℕ → Type 0 where
  pt    : (n : ℕ) → A → Q A n
  hub   : (n : ℕ) → ((k : ℕ) → Q A (add k n)) → Q A n
  spoke : (n : ℕ) → (f : (k : ℕ) → Q A (add k n)) → (i : 𝕀) → Q A n [i = 0 ↦ hub n f | i = 1 ↦ f zero]

E : (A : Type 0) (P : (n : ℕ) → Q A n → Type 0)
  → (mpt : (n : ℕ) (a : A) → P n (pt n a))
  → (mhub : (n : ℕ) (f : (k : ℕ) → Q A (add k n)) (fd : (k : ℕ) → P (add k n) (f k)) → P n (hub n f))
  → (msp : (n : ℕ) (f : (k : ℕ) → Q A (add k n)) (fd : (k : ℕ) → P (add k n) (f k))
           → PathP (i. P n (spoke A n f i)) (mhub n f fd) (fd zero))
  → (n : ℕ) (q : Q A n) → P n q
E = λ A. elim Q {0} A

-- into ℕ with a loop method that is a genuine path between the two prescribed endpoints:
-- mhub … = fd zero definitionally here, so the constant path fits
toN : (A : Type 0) (n : ℕ) → Q A n → ℕ
toN = λ A n q. elim Q {0} A (λ _ _. ℕ) (λ _ _. suc zero) (λ n f fd. fd zero) (λ n f fd. ⟨_⟩ fd zero) n q

spoke-β : (A : Type 0) (n : ℕ) (f : (k : ℕ) → Q A (add k n)) (i : 𝕀)
        → Path ℕ (toN A n (spoke A n f i)) (toN A (add zero n) (f zero))
spoke-β = λ A n f (i : 𝕀). ⟨_⟩ toN A n (spoke A n f i)

ex : Q ℕ (suc zero)
ex = hub (suc zero) (λ k. pt (add k (suc zero)) k)

got : ℕ
got = toN ℕ (suc zero) ex

got-one : Path ℕ got (suc zero)
got-one = ⟨_⟩ suc zero
