-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- noConfusion for ℕ by hand: injectivity and disjointness of constructors
-- derived from the eliminator alone, with a Leibniz equality standing in for the identity
-- type of a later stage. NoConfusion P m n is computed by a nested large elimination; the
-- universe bookkeeping is explicit because universes are not cumulative.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

LEq {ℓ} : ℕ → ℕ → Type (ℓ + 1)
LEq = λ m n. (Q : ℕ → Type ℓ) → Q m → Q n

lrefl {ℓ} : (n : ℕ) → LEq {ℓ} n n
lrefl = λ n Q q. q

-- zero/zero ↦ P → P;  suc m/suc n ↦ (m ≡ n → P) → P;  otherwise ↦ P
NoConfusion {ℓ} : (P : Type (ℓ + 1)) → ℕ → ℕ → Type (ℓ + 1)
NoConfusion = λ P m n.
  elim ℕ {ℓ + 2} (λ _. Type (ℓ + 1))
    (elim ℕ {ℓ + 2} (λ _. Type (ℓ + 1)) (P → P) (λ k _. P) n)
    (λ m' _. elim ℕ {ℓ + 2} (λ _. Type (ℓ + 1)) P (λ n' _. (LEq {ℓ} m' n' → P) → P) n)
    m

diag {ℓ} : (P : Type (ℓ + 1)) → (n : ℕ) → NoConfusion {ℓ} P n n
diag = λ P n. elim ℕ {ℓ + 1} (λ n. NoConfusion {ℓ} P n n) (λ p. p) (λ k _ f. f (lrefl {ℓ} k)) n

noConfusion {ℓ} : (P : Type (ℓ + 1)) → (m n : ℕ) → LEq {ℓ + 1} m n → NoConfusion {ℓ} P m n
noConfusion = λ P m n e. e (λ k. NoConfusion {ℓ} P m k) (diag {ℓ} P m)

-- consequences: suc is injective, zero is not a successor
sucInj : (m n : ℕ) → LEq {1} (suc m) (suc n) → LEq {0} m n
sucInj = λ m n e. noConfusion {0} (LEq {0} m n) (suc m) (suc n) e (λ p. p)

zeroNotSuc : (n : ℕ) → LEq {1} zero (suc n) → (P : Type 1) → P
zeroNotSuc = λ n e P. noConfusion {0} P zero (suc n) e
