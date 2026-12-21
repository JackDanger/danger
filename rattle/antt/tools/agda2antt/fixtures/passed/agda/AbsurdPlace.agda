-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module AbsurdPlace where
open import Pre

-- A helper's call of its parent has a variable that the helper binds itself at a place that the
-- parent matches on ONLY by an absurd pattern. The recursion goes down on another argument.

data Or (A B : Set) : Set where
  inl : A → Or A B
  inr : B → Or A B

data Lt : ℕ → ℕ → Set where
  lz : {m : ℕ} → Lt zero (suc m)
  ls : {k m : ℕ} → Lt k m → Lt (suc k) (suc m)

or : Bool → Bool → Bool
or true b = true
or false b = b

or-true : (a b : Bool) → or a b ≡ true → Or (a ≡ true) (b ≡ true)
or-true true b e = inl refl
or-true false b e = inr e

anyB : ℕ → (ℕ → Bool) → Bool
anyB zero p = false
anyB (suc m) p = or (anyB m p) (p m)

cong-suc : {k m : ℕ} → k ≡ m → suc k ≡ suc m
cong-suc refl = refl

split : (k m : ℕ) → Lt k (suc m) → Or (Lt k m) (k ≡ m)
split zero zero lz = inr refl
split zero (suc m) lz = inl lz
split (suc k) zero (ls ())
split (suc k) (suc m) (ls l) = step (split k m l)
  where
  step : Or (Lt k m) (k ≡ m) → Or (Lt (suc k) (suc m)) (suc k ≡ suc m)
  step (inl x) = inl (ls x)
  step (inr e) = inr (cong-suc e)

-- the place is the last one
a1 : (m : ℕ) (p : ℕ → Bool) → anyB m p ≡ true → ℕ
a1 zero p ()
a1 (suc m) p e = pick (or-true (anyB m p) (p m) e)
  where
  pick : Or (anyB m p ≡ true) (p m ≡ true) → ℕ
  pick (inl e′) = a1 m p e′
  pick (inr q) = m

-- another argument of the call differs from the clause's too
a2 : (m : ℕ) → L → (k : ℕ) → Lt k m → L
a2 zero xs k ()
a2 (suc m) xs k l = pick (split k m l)
  where
  pick : Or (Lt k m) (k ≡ m) → L
  pick (inl l′) = a2 m (cons m xs) k l′
  pick (inr _) = cons k xs

-- an argument of the clause's own stands after the place
a3 : (m k : ℕ) → Lt k m → L → L
a3 zero k () xs
a3 (suc m) k l xs = pick (split k m l)
  where
  pick : Or (Lt k m) (k ≡ m) → L
  pick (inl l′) = cons m (a3 m k l′ xs)
  pick (inr _) = xs

e-a1a : a1 n3 even? refl ≡ zero
e-a1a = refl
e-a1b : a1 n3 (λ n → even? (suc n)) refl ≡ n1
e-a1b = refl
e-a2 : a2 n3 nil n1 (ls lz) ≡ cons n1 (cons n2 nil)
e-a2 = refl
e-a3 : a3 n3 n1 (ls lz) (cons n5 nil) ≡ cons n2 (cons n5 nil)
e-a3 = refl
