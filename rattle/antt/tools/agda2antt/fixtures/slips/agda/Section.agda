-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A recursive call handed over as a function: 'λ b → cnt f b' is stored by Agda as the section
-- 'cnt f'. At a match that antt makes by index equations a recursive call may not be a section,
-- so the converter writes the call out again.
module Section where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x

-- 'da' ends at 'plus m n', which cannot compute: antt matches on 'D' by index equations
data D : ℕ → Set where
  dl : D zero
  da : {m n : ℕ} → D m → D n → D (plus m n)

-- the left subtree's count is doubled before the right one takes it: exchanged fields or a
-- dropped argument give another value
cnt : {m : ℕ} → D m → ℕ → ℕ
cnt dl       a = suc a
cnt (da f x) a = app (λ b → cnt x b) (plus r r)
  where
  r : ℕ
  r = app (λ b → cnt f b) (suc a)

d : D zero
d = da dl (da dl dl)

cnt-it : cnt d zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero)))))))))))))
cnt-it = refl

-- a hidden argument between the matched one and the one the section leaves out
pick : {m : ℕ} → D m → {b : Bool} → ℕ → ℕ
pick dl       {true}  a = a
pick dl       {false} a = suc a
pick (da f x) {b}     a = app (λ c → pick f {b} c) (pick x {b} a)

pick-it : pick d {false} zero ≡ suc (suc (suc zero))
pick-it = refl

-- a where-helper hands its parent over
tot : {m : ℕ} → D m → ℕ → ℕ
tot dl       a = suc a
tot (da f x) a = go (suc a)
  where
  go : ℕ → ℕ
  go y = app (λ b → tot f b) (plus (tot x y) (tot x y))

tot-it : tot d zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero)))))))))))))))
tot-it = refl
