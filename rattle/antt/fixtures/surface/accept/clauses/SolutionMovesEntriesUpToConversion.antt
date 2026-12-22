-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- PAIRS OF SPELLINGS: `t : K n` with `K n = ℕ`, beside `t : ℕ`. What a step binds again goes by position, not by what a type mentions, so both of a
-- pair get one verdict and terms that convert (matches §1.3, Law 1; §5.1). In `g` and in three pairs a variable is solved by a term over an argument that is declared after it: a
-- crossing; the side hangs on that argument at every instance, and it is left alone where it stands (matches §6.3, the third left-out; §7.6, premise 4). Those seven guard against a refusal as
-- `match-equation-solves-a-variable-by-what-stands-after-it`. With the later argument declared first:
-- SolutionMovesEntriesUpToConversionTwin.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

data Eq : ℕ → ℕ → Type 0 where
  rfl : (k : ℕ) → Eq k k

abbrev K : ℕ → Type 0
K n = ℕ

abbrev sn : (n : ℕ) → Fin (suc n) → ℕ → K n → ℕ → ℕ
sn n fz m t a = a
sn n (fs i) zero t a = a
sn n (fs i) (suc m) t a = sn n (fs i) m t a

abbrev sn' : (n : ℕ) → Fin (suc n) → ℕ → ℕ → ℕ → ℕ
sn' n fz m t a = a
sn' n (fs i) zero t a = a
sn' n (fs i) (suc m) t a = sn' n (fs i) m t a

abbrev g : (n : ℕ) → K n → (y : ℕ) → Eq (suc y) n → ℕ → ℕ
g n x y (rfl _) zero = x
g n x y (rfl _) (suc m) = g n x y (rfl _) m

data T : ℕ → Type 0 where
  mk : (k : ℕ) → ℕ → T k

abbrev val : (k : ℕ) → T k → ℕ
val k (mk _ x) = x

abbrev q : (n : ℕ) → Eq zero n → ℕ → T n → T zero → ℕ
q n (rfl _) zero t a = val zero a
q n (rfl _) (suc m) t a = q n (rfl _) m t a

-- sn 1 (fs fz) 1 0 1 = sn 1 (fs fz) 0 0 1 = 1 ; sn' likewise 1 ; g 1 2 0 (rfl 1) 1 = g 1 2 0 (rfl 1) 0 = 2 ;
-- q 0 (rfl 0) 1 (mk 0 1) (mk 0 2) = q 0 (rfl 0) 0 (mk 0 1) (mk 0 2) = val 0 (mk 0 2) = 2   →  6
abbrev probe : ℕ
probe = sn (suc zero) (fs fz) (suc zero) zero (suc zero)
      + sn' (suc zero) (fs fz) (suc zero) zero (suc zero)
      + g (suc zero) (suc (suc zero)) zero (rfl (suc zero)) (suc zero)
      + q zero (rfl zero) (suc zero) (mk zero (suc zero)) (mk zero (suc (suc zero)))

-- A solution for a variable in the matched type's PARAMETERS (`y` in `Eq y (double u)`: the match on `rfl` solves it)
-- refuses what it cannot move and whose type depends on `y`. `t : K y` only spells `y`: it stays in place, as `t : ℕ`
-- does in the primed twins, and all four are admitted, where the goal names `t` (pg2) and where a moved argument's
-- type does (pg3).
data Eq' {A : Type 0} (x : A) : (x' : A) → Type 0 where
  rfl' : Eq' {A = A} x x

abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

data Vec' : ℕ → Type 0 where
  vn : Vec' zero
  vc : {n : ℕ} → ℕ → Vec' n → Vec' (suc n)

abbrev P : ℕ → ℕ → Type 0
P y t = Vec' y

abbrev pg2 : (y : ℕ) → (t : K y) → (u : ℕ) → Eq' {A = ℕ} y (double u) → Eq' t t
pg2 y t u rfl' = rfl'

abbrev pg2' : (y : ℕ) → (t : ℕ) → (u : ℕ) → Eq' {A = ℕ} y (double u) → Eq' t t
pg2' y t u rfl' = rfl'

abbrev pg3 : (y : ℕ) → (t : K y) → P y t → (u : ℕ) → Eq' {A = ℕ} y (double u) → ℕ
pg3 y t v u rfl' = u

abbrev pg3' : (y : ℕ) → (t : ℕ) → P y t → (u : ℕ) → Eq' {A = ℕ} y (double u) → ℕ
pg3' y t v u rfl' = u

-- The solution itself mentions `t` (`Eq' y (double t)`): the occurs check clears it up to unfolding, and `t : K y`, which
-- only spells `y`, stays in place as `t : ℕ` does; read by occurrence it was moved and the equation's type restated over a
-- `t` it no longer named (a TypeMismatch on this right program).
abbrev pz : (y : ℕ) → (t : K y) → Eq' {A = ℕ} y (double t) → ℕ
pz y t rfl' = t

abbrev pz' : (y : ℕ) → (t : ℕ) → Eq' {A = ℕ} y (double t) → ℕ
pz' y t rfl' = t
