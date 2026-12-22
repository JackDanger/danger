-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`IS`'s index is a parameter, `data IS (n : ℕ)`:
-- matches §14.4 (b). What stands below on how such a match is compiled tells of an earlier compiler.)
-- A structural recursion on an indexed family (`Fin n`, with `_` placeholders in the calls)
-- beneath one, two and three circle patterns: each circle's cube is commuted, the `Fin` split's
-- point cases become definitions its faces name, and every placeholder and implicit at a leaf is
-- a metavariable whose telescope holds the `Fin` split's line hypothesis. Two things keep the
-- cost linear in what is written (docs/elaborator/s5-metavariables.md §5.9): a fresh
-- metavariable's telescope keeps the in-task definitions FOLDED (the kernel's read-back mode
-- `SolvedMetasExcept`), and placeholders solved to one another are not §5.9 sharing candidates
-- (`is_meta_alias`). Without them `qr2` took 22 M elaboration steps and `qr3` exceeded the
-- default step limit; with them 250 k and 742 k, about ×2.5 of
-- the same clauses with every split inside the cubes. This fixture is the gate's witness that
-- `qr3` stays inside the default limit.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data IS (n : ℕ) : Type 0 where
  ib : IS n
  il : (i : 𝕀) → IS n [ i = 0 ↦ ib | i = 1 ↦ ib ]
abbrev qr0 : (n : ℕ) → IS n → Fin n → ℕ
qr0  n ib fz = zero
qr0  n ib (fs z) = suc (qr0  _ ib z)
qr0  n (il k) fz = zero
qr0  n (il k) (fs z) = suc (qr0  _ (il k) z)
abbrev qr1 : S¹ → (n : ℕ) → IS n → Fin n → ℕ
qr1 base n ib fz = zero
qr1 base n ib (fs z) = suc (qr1 base _ ib z)
qr1 base n (il k) fz = zero
qr1 base n (il k) (fs z) = suc (qr1 base _ (il k) z)
qr1 (loop i0) n ib fz = zero
qr1 (loop i0) n ib (fs z) = suc (qr1 (loop i0) _ ib z)
qr1 (loop i0) n (il k) fz = zero
qr1 (loop i0) n (il k) (fs z) = suc (qr1 (loop i0) _ (il k) z)
abbrev qr2 : S¹ → S¹ → (n : ℕ) → IS n → Fin n → ℕ
qr2 base base n ib fz = zero
qr2 base base n ib (fs z) = suc (qr2 base base _ ib z)
qr2 base base n (il k) fz = zero
qr2 base base n (il k) (fs z) = suc (qr2 base base _ (il k) z)
qr2 (loop i0) base n ib fz = zero
qr2 (loop i0) base n ib (fs z) = suc (qr2 (loop i0) base _ ib z)
qr2 (loop i0) base n (il k) fz = zero
qr2 (loop i0) base n (il k) (fs z) = suc (qr2 (loop i0) base _ (il k) z)
qr2 base (loop i1) n ib fz = zero
qr2 base (loop i1) n ib (fs z) = suc (qr2 base (loop i1) _ ib z)
qr2 base (loop i1) n (il k) fz = zero
qr2 base (loop i1) n (il k) (fs z) = suc (qr2 base (loop i1) _ (il k) z)
qr2 (loop i0) (loop i1) n ib fz = zero
qr2 (loop i0) (loop i1) n ib (fs z) = suc (qr2 (loop i0) (loop i1) _ ib z)
qr2 (loop i0) (loop i1) n (il k) fz = zero
qr2 (loop i0) (loop i1) n (il k) (fs z) = suc (qr2 (loop i0) (loop i1) _ (il k) z)
abbrev qr3 : S¹ → S¹ → S¹ → (n : ℕ) → IS n → Fin n → ℕ
qr3 base base base n ib fz = zero
qr3 base base base n ib (fs z) = suc (qr3 base base base _ ib z)
qr3 base base base n (il k) fz = zero
qr3 base base base n (il k) (fs z) = suc (qr3 base base base _ (il k) z)
qr3 (loop i0) base base n ib fz = zero
qr3 (loop i0) base base n ib (fs z) = suc (qr3 (loop i0) base base _ ib z)
qr3 (loop i0) base base n (il k) fz = zero
qr3 (loop i0) base base n (il k) (fs z) = suc (qr3 (loop i0) base base _ (il k) z)
qr3 base (loop i1) base n ib fz = zero
qr3 base (loop i1) base n ib (fs z) = suc (qr3 base (loop i1) base _ ib z)
qr3 base (loop i1) base n (il k) fz = zero
qr3 base (loop i1) base n (il k) (fs z) = suc (qr3 base (loop i1) base _ (il k) z)
qr3 (loop i0) (loop i1) base n ib fz = zero
qr3 (loop i0) (loop i1) base n ib (fs z) = suc (qr3 (loop i0) (loop i1) base _ ib z)
qr3 (loop i0) (loop i1) base n (il k) fz = zero
qr3 (loop i0) (loop i1) base n (il k) (fs z) = suc (qr3 (loop i0) (loop i1) base _ (il k) z)
qr3 base base (loop i2) n ib fz = zero
qr3 base base (loop i2) n ib (fs z) = suc (qr3 base base (loop i2) _ ib z)
qr3 base base (loop i2) n (il k) fz = zero
qr3 base base (loop i2) n (il k) (fs z) = suc (qr3 base base (loop i2) _ (il k) z)
qr3 (loop i0) base (loop i2) n ib fz = zero
qr3 (loop i0) base (loop i2) n ib (fs z) = suc (qr3 (loop i0) base (loop i2) _ ib z)
qr3 (loop i0) base (loop i2) n (il k) fz = zero
qr3 (loop i0) base (loop i2) n (il k) (fs z) = suc (qr3 (loop i0) base (loop i2) _ (il k) z)
qr3 base (loop i1) (loop i2) n ib fz = zero
qr3 base (loop i1) (loop i2) n ib (fs z) = suc (qr3 base (loop i1) (loop i2) _ ib z)
qr3 base (loop i1) (loop i2) n (il k) fz = zero
qr3 base (loop i1) (loop i2) n (il k) (fs z) = suc (qr3 base (loop i1) (loop i2) _ (il k) z)
qr3 (loop i0) (loop i1) (loop i2) n ib fz = zero
qr3 (loop i0) (loop i1) (loop i2) n ib (fs z) = suc (qr3 (loop i0) (loop i1) (loop i2) _ ib z)
qr3 (loop i0) (loop i1) (loop i2) n (il k) fz = zero
qr3 (loop i0) (loop i1) (loop i2) n (il k) (fs z) = suc (qr3 (loop i0) (loop i1) (loop i2) _ (il k) z)

abbrev probe : (i j k : 𝕀) → ℕ
probe i j k = qr3 (loop i) (loop j) (loop k) (suc (suc zero)) (il k) (fs fz)
