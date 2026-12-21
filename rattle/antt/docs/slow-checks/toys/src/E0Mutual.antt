-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Toy of docs/slow-checks/0-where.md: where helpers in a mutual block, each using the one before twice. lifted12 has the helpers at the top level.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mutual
  block6 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  block6 f zero = zero
  block6 f (suc k) = f h6 (other6 f k)
    where
      h0 : ℕ
      h0 = k

      h1 : ℕ
      h1 = f h0 h0

      h2 : ℕ
      h2 = f h1 h1

      h3 : ℕ
      h3 = f h2 h2

      h4 : ℕ
      h4 = f h3 h3

      h5 : ℕ
      h5 = f h4 h4

      h6 : ℕ
      h6 = f h5 h5

  other6 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  other6 f zero = zero
  other6 f (suc k) = block6 f k

mutual
  block9 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  block9 f zero = zero
  block9 f (suc k) = f h9 (other9 f k)
    where
      h0 : ℕ
      h0 = k

      h1 : ℕ
      h1 = f h0 h0

      h2 : ℕ
      h2 = f h1 h1

      h3 : ℕ
      h3 = f h2 h2

      h4 : ℕ
      h4 = f h3 h3

      h5 : ℕ
      h5 = f h4 h4

      h6 : ℕ
      h6 = f h5 h5

      h7 : ℕ
      h7 = f h6 h6

      h8 : ℕ
      h8 = f h7 h7

      h9 : ℕ
      h9 = f h8 h8

  other9 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  other9 f zero = zero
  other9 f (suc k) = block9 f k

mutual
  block12 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  block12 f zero = zero
  block12 f (suc k) = f h12 (other12 f k)
    where
      h0 : ℕ
      h0 = k

      h1 : ℕ
      h1 = f h0 h0

      h2 : ℕ
      h2 = f h1 h1

      h3 : ℕ
      h3 = f h2 h2

      h4 : ℕ
      h4 = f h3 h3

      h5 : ℕ
      h5 = f h4 h4

      h6 : ℕ
      h6 = f h5 h5

      h7 : ℕ
      h7 = f h6 h6

      h8 : ℕ
      h8 = f h7 h7

      h9 : ℕ
      h9 = f h8 h8

      h10 : ℕ
      h10 = f h9 h9

      h11 : ℕ
      h11 = f h10 h10

      h12 : ℕ
      h12 = f h11 h11

  other12 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  other12 f zero = zero
  other12 f (suc k) = block12 f k

g0 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g0 f k = k

g1 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g1 f k = f (g0 f k) (g0 f k)

g2 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g2 f k = f (g1 f k) (g1 f k)

g3 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g3 f k = f (g2 f k) (g2 f k)

g4 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g4 f k = f (g3 f k) (g3 f k)

g5 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g5 f k = f (g4 f k) (g4 f k)

g6 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g6 f k = f (g5 f k) (g5 f k)

g7 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g7 f k = f (g6 f k) (g6 f k)

g8 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g8 f k = f (g7 f k) (g7 f k)

g9 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g9 f k = f (g8 f k) (g8 f k)

g10 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g10 f k = f (g9 f k) (g9 f k)

g11 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g11 f k = f (g10 f k) (g10 f k)

g12 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
g12 f k = f (g11 f k) (g11 f k)

mutual
  lifted12 : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  lifted12 f zero = zero
  lifted12 f (suc k) = f (g12 f k) (lifted_other f k)

  lifted_other : (f : ℕ → ℕ → ℕ) → ℕ → ℕ
  lifted_other f zero = zero
  lifted_other f (suc k) = lifted12 f k
