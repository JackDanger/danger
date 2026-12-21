-- expect: accept
-- nf: test
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- matches §7.4's injectivity and conflict steps at a SORT OF A MUTUAL SIGNATURE (
-- matches §7.4–§6.7): each sort of a `mutual` block has its derived `NoConfusion`, so an
-- inversion through a family indexed by a value of such a sort elaborates like VecHeadTail's —
-- the written clauses need injectivity at that sort (`numOf`, `argOf`, whose second field
-- equation is at the OTHER sort), the unwritten ones conflict (`sClo`, `isLit`), and `tailLen`'s
-- block lives in Type 1 with the goal in Type 0 (the universe-padded `R⁺ = Unit {1} → ℕ`). Guards against
-- the refusal "index equation(s) could not be discharged … a mutual signature". `test` is 1 + 3 + 1.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

mutual
  data Tm : Type 0 where
    lit : ℕ → Tm
    app : Tm → Vl → Tm
  data Vl : Type 0 where
    num : ℕ → Vl
    clo : Tm → Vl → Vl

data Shape : Vl → Type 0 where
  sNum : (n : ℕ) → Shape (num n)
  sClo : (t : Tm) (v : Vl) → Shape (clo t v)

abbrev numOf : (n : ℕ) → Shape (num n) → ℕ
numOf n (sNum k) = k

data IsApp : Tm → Type 0 where
  isApp : (f : Tm) (a : Vl) → IsApp (app f a)
  isLit : (n : ℕ) → IsApp (lit n)

abbrev argOf : (f : Tm) (a : Vl) → IsApp (app f a) → Vl
argOf f a (isApp g b) = b

abbrev size : Vl → ℕ
size (num n) = n
size (clo t v) = suc (size v)

mutual
  data BT : Type 1 where
    bleaf : Type 0 → BT
    bnode : BF → BT
  data BF : Type 1 where
    bnil : BF
    bcons : BT → BF → BF

data IsCons : BF → Type 1 where
  ic : (t : BT) (f : BF) → IsCons (bcons t f)

abbrev tailLen : (t : BT) (f : BF) → IsCons (bcons t f) → ℕ
tailLen t f (ic t' f') = lenF f'
  where
    lenF : BF → ℕ
    lenF bnil = zero
    lenF (bcons _ r) = suc (lenF r)

abbrev test : ℕ
test = numOf (suc zero) (sNum (suc zero)) + size (argOf (lit zero) (clo (lit zero) (num (suc (suc zero)))) (isApp (lit zero) (clo (lit zero) (num (suc (suc zero)))))) + tailLen (bleaf ℕ) (bcons (bleaf ℕ) bnil) (ic (bleaf ℕ) (bcons (bleaf ℕ) bnil))
