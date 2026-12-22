-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The source of `Prim.Native.Nat.Arith`'s core text. No proof looks through an operation: each goes by the operation's equations, so it
-- runs once the operations are bound. What the tactics name and need not compute is shut; the rest unfolds.
from Prim.Native.Nat use
    Ordering, compare, div_helper, max, min, mod_helper, one, pred, suc, suc-le-suc, zero, zero-le,
    ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌
use Prim.Native.Nat.add as Add
use Prim.Native.Nat.compare as Compare
use Prim.Native.Nat.div as Div
use Prim.Native.Nat.max as Max
use Prim.Native.Nat.min as Min
use Prim.Native.Nat.mod as Mod
use Prim.Native.Nat.mul as Mul
use Prim.Native.Nat.pow as Pow
use Prim.Native.Nat.sub as Sub

-- Paths between numbers.

abbrev pub back : {a b : ℕ} → Path ℕ a b → Path ℕ b a
back {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ _. a ]

infixr 30 ◌then◌
abbrev pub ◌then◌ : {a b c : ℕ} → Path ℕ a b → Path ℕ b c → Path ℕ a c
◌then◌ {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]

abbrev pub under : (f : ℕ → ℕ) {a b : ℕ} → Path ℕ a b → Path ℕ (f a) (f b)
under f p = λ i. f (p i)

abbrev pub le_by : {a b c d : ℕ} → Path ℕ a c → Path ℕ b d → c ≤ d → a ≤ b
le_by p q h = coe 1 0 (i. p i ≤ q i) h

-- The order.

abbrev pub le_pred : {a b : ℕ} → a ≤ b → pred a ≤ pred b
le_pred h = elim h as (λ a b _. pred a ≤ pred b) [ zero-le ↦ zero-le | suc-le-suc k ↦ k ]

abbrev pub not_below_zero : {a : ℕ} → a < zero → ⊥
not_below_zero h =
    elim h
      as (λ a b _. elim a as (λ _. Type 0) [
        | zero ↦ Unit {0}
        | suc _ ↦ elim b as (λ _. Type 0) [ zero ↦ ⊥ | suc _ ↦ Unit {0} ]
      ]) [ zero-le ↦ tt | suc-le-suc _ ↦ tt ]

pub by_contra : (a b : ℕ) → (b < a → ⊥) → a ≤ b
by_contra zero b f = zero-le
by_contra (suc a) zero f = absurd (f (suc-le-suc zero-le))
by_contra (suc a) (suc b) f = suc-le-suc (by_contra a b λ k. f (suc-le-suc k))

pub both_ways : (a b : ℕ) → a ≤ b → b ≤ a → Path ℕ a b
both_ways zero zero p q = λ _. zero
both_ways zero (suc b) p q = absurd (not_below_zero q)
both_ways (suc a) zero p q = absurd (not_below_zero p)
both_ways (suc a) (suc b) p q = λ ι. suc (both_ways a b (le_pred p) (le_pred q) ι)

pub not-le : (a b : ℕ) → ¬ (a ≤ b) → b < a
not-le a b h = by_contra (suc b) a λ k. h (le_pred k)

pub from_false : (G : Type 0) → ⊥ → G
from_false G = absurd

abbrev pub le_self : (a : ℕ) → a ≤ a
le_self zero = zero-le
le_self (suc a) = suc-le-suc (le_self a)

abbrev pub le_of_eq : {a b : ℕ} → Path ℕ a b → a ≤ b
le_of_eq {b = b} p = le_by p (λ _. b) (le_self b)

abbrev pub not_both : (a b : ℕ) → a < b → b ≤ a → ⊥
not_both a zero p q = not_below_zero p
not_both zero (suc b) p q = not_below_zero q
not_both (suc a) (suc b) p q = not_both a b (le_pred p) (le_pred q)

abbrev pub le_then : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
le_then zero b c p q = zero-le
le_then (suc a) zero c p q = absurd (not_below_zero p)
le_then (suc a) (suc b) zero p q = absurd (not_below_zero q)
le_then (suc a) (suc b) (suc c) p q = suc-le-suc (le_then a b c (le_pred p) (le_pred q))

abbrev pub le_suc : (a : ℕ) → a ≤ suc a
le_suc zero = zero-le
le_suc (suc a) = suc-le-suc (le_suc a)

abbrev pub le_of_lt : (a b : ℕ) → a < b → a ≤ b
le_of_lt a b = le_then a (suc a) b (le_suc a)

-- What `compare` says.

abbrev pub Says : ℕ → ℕ → Ordering → Type 0
Says a b o = elim o as (λ _. Type 0) [
  | Ordering.lt ↦ a < b
  | Ordering.eq ↦ Path ℕ a b
  | Ordering.gt ↦ b < a
]

abbrev pub says : (a b : ℕ) → Says a b (compare a b)
says zero zero = coe 1 0 (i. Says zero zero (Compare.zero-zero i)) λ _. zero
says zero (suc b) = coe 1 0 (i. Says zero (suc b) (Compare.zero-suc b i)) (suc-le-suc zero-le)
says (suc a) zero = coe 1 0 (i. Says (suc a) zero (Compare.suc-zero a i)) (suc-le-suc zero-le)
says (suc a) (suc b) = coe 1 0 (i. Says (suc a) (suc b) (Compare.suc-suc a b i)) (
    (elim (compare a b) as (λ o. Says a b o → Says (suc a) (suc b) o) [
      | Ordering.lt ↦ λ h. suc-le-suc h
      | Ordering.eq ↦ λ e ι. suc (e ι)
      | Ordering.gt ↦ λ h. suc-le-suc h
    ])
      (says a b))

abbrev pub said : (a b : ℕ) (o : Ordering) → Path Ordering (compare a b) o → Says a b o
said a b o e = coe 0 1 (i. Says a b (e i)) (says a b)

pub compare-lt : (a b : ℕ) → Path Ordering (compare a b) Ordering.lt → a < b
compare-lt a b e = not-le b a (not_both a b (said a b Ordering.lt e))

pub compare-eq : (a b : ℕ) → Path Ordering (compare a b) Ordering.eq → Path ℕ a b
compare-eq a b e = said a b Ordering.eq e

pub compare-gt : (a b : ℕ) → Path Ordering (compare a b) Ordering.gt → b < a
compare-gt a b e = not-le a b (not_both b a (said a b Ordering.gt e))

-- (by `compare`, so that a run at long numerals takes its case at once)
pub le_cases : (a b : ℕ) (G : Type 0) → (a ≤ b → G) → (b < a → G) → G
le_cases a b G l r =
    (elim (compare a b) as (λ o. Says a b o → G) [
      | Ordering.lt ↦ λ h. l (by_contra a b λ k. not_both b a k (le_of_lt a b h))
      | Ordering.eq ↦ λ e. l (by_contra a b λ k. not_both b a k (le_of_eq e))
      | Ordering.gt ↦ λ h. r (not-le a b (not_both b a h))
    ])
      (says a b)

abbrev pub either : (a b : ℕ) (G : Type 0) → (a ≤ b → G) → (b ≤ a → G) → G
either a b G l r = le_cases a b G l λ h. r (le_of_lt b a h)

pub ne_cases : (a b : ℕ) (G : Type 0) → ¬ (Path ℕ a b) → (a < b → G) → (b < a → G) → G
ne_cases a b G n l r =
    le_cases a b G (λ p. le_cases b a G (λ q. absurd (n (both_ways a b p q))) l) r

pub pred_cases : (a : ℕ) (G : Type 0)
    → (Path ℕ a zero → Path ℕ (pred a) zero → G)
    → (Path ℕ (suc (pred a)) a → G)
    → G
pred_cases zero G l r = l (λ _. zero) λ _. zero
pred_cases (suc a) G l r = r λ _. suc a

-- Sums and products.

abbrev pub add_zero : (a : ℕ) → Path ℕ (a + zero) a
add_zero zero = Add.zero zero
add_zero (suc a) = Add.suc a zero then λ ι. suc (add_zero a ι)

abbrev pub add_suc : (a b : ℕ) → Path ℕ (a + suc b) (suc (a + b))
add_suc zero b = Add.zero (suc b) then under suc (back (Add.zero b))
add_suc (suc a) b = Add.suc a (suc b) then under suc (add_suc a b then back (Add.suc a b))

abbrev pub add_comm : (a b : ℕ) → Path ℕ (a + b) (b + a)
add_comm zero b = Add.zero b then back (add_zero b)
add_comm (suc a) b = Add.suc a b then (λ ι. suc (add_comm a b ι)) then back (add_suc b a)

abbrev pub add_assoc : (a b c : ℕ) → Path ℕ (a + b + c) (a + (b + c))
add_assoc zero b c = (λ ι. (Add.zero b ι) + c) then back (Add.zero (b + c))
add_assoc (suc a) b c =
    (λ ι. (Add.suc a b ι) + c)
    then Add.suc (a + b) c
    then (λ ι. suc (add_assoc a b c ι))
    then back (Add.suc a (b + c))

abbrev pub add_swap : (a b c : ℕ) → Path ℕ (a + (b + c)) (b + (a + c))
add_swap a b c = back (add_assoc a b c) then (λ ι. (add_comm a b ι) + c) then add_assoc b a c

abbrev pub mul_zero : (a : ℕ) → Path ℕ (a * zero) zero
mul_zero zero = Mul.zero zero
mul_zero (suc a) = Mul.suc a zero then Add.zero (a * zero) then mul_zero a

abbrev pub mul_suc : (a b : ℕ) → Path ℕ (a * suc b) (a + a * b)
mul_suc zero b = Mul.zero (suc b) then back (Add.zero (zero * b) then Mul.zero b)
mul_suc (suc a) b =
    Mul.suc a (suc b)
    then Add.suc b (a * suc b)
    then under suc (
        (λ ι. b + (mul_suc a b ι))
        then add_swap b a (a * b)
        then under (λ x. a + x) (back (Mul.suc a b)))
    then back (Add.suc a (suc a * b))

abbrev pub mul_comm : (a b : ℕ) → Path ℕ (a * b) (b * a)
mul_comm zero b = Mul.zero b then back (mul_zero b)
mul_comm (suc a) b = Mul.suc a b then (λ ι. b + (mul_comm a b ι)) then back (mul_suc b a)

abbrev pub add_mul : (a b c : ℕ) → Path ℕ ((a + b) * c) (a * c + b * c)
add_mul zero b c =
    (λ ι. (Add.zero b ι) * c) then back ((λ ι. (Mul.zero c ι) + b * c) then Add.zero (b * c))
add_mul (suc a) b c =
    (λ ι. (Add.suc a b ι) * c)
    then Mul.suc (a + b) c
    then (λ ι. c + (add_mul a b c ι))
    then back ((λ ι. (Mul.suc a c ι) + b * c) then add_assoc c (a * c) (b * c))

abbrev pub mul_add : (c a b : ℕ) → Path ℕ (c * (a + b)) (c * a + c * b)
mul_add c a b = mul_comm c (a + b) then add_mul a b c then λ i. mul_comm a c i + mul_comm b c i

abbrev pub mul_assoc : (a b c : ℕ) → Path ℕ (a * b * c) (a * (b * c))
mul_assoc zero b c = (λ ι. (Mul.zero b ι) * c) then Mul.zero c then back (Mul.zero (b * c))
mul_assoc (suc a) b c =
    (λ ι. (Mul.suc a b ι) * c)
    then add_mul b (a * b) c
    then (λ ι. b * c + (mul_assoc a b c ι))
    then back (Mul.suc a (b * c))

abbrev pub mul_swap : (a b c : ℕ) → Path ℕ (a * (b * c)) (b * (a * c))
mul_swap a b c = back (mul_assoc a b c) then (λ ι. (mul_comm a b ι) * c) then mul_assoc b a c

abbrev pub one_mul : (a : ℕ) → Path ℕ (one * a) a
one_mul a = Mul.suc zero a then (λ ι. a + (Mul.zero a ι)) then add_zero a

abbrev pub mul_one : (a : ℕ) → Path ℕ (a * one) a
mul_one a = mul_comm a one then one_mul a

abbrev pub le_add : (k : ℕ) {a b : ℕ} → a ≤ b → k + a ≤ k + b
le_add zero h = le_by (Add.zero _) (Add.zero _) h
le_add (suc k) h = le_by (Add.suc k _) (Add.suc k _) (suc-le-suc (le_add k h))

abbrev pub add_le_add : {a b c d : ℕ} → a ≤ b → c ≤ d → a + c ≤ b + d
add_le_add {a = a} {b = b} {c = c} {d = d} p q =
    le_then (a + c) (a + d) (b + d) (le_add a q) (le_by (add_comm a d) (add_comm b d) (le_add d p))

abbrev pub le_sum : (a b : ℕ) → a ≤ a + b
le_sum a b = le_by (back (add_zero a)) (λ _. a + b) (le_add a zero-le)

pub le_mul : (k a b : ℕ) → a ≤ b → k * a ≤ k * b
le_mul zero a b h = le_by (Mul.zero a) (λ _. zero * b) zero-le
le_mul (suc k) a b h = le_by (Mul.suc k a) (Mul.suc k b) (add_le_add h (le_mul k a b h))

-- Differences, the least and the greatest.

abbrev pub sub_add : {a b : ℕ} → b ≤ a → Path ℕ (a - b + b) a
sub_add h = elim h as (λ b a _. Path ℕ (a - b + b) a) [
  | zero-le {n = a} ↦ add_zero (a - zero) then Sub.zero a
  | suc-le-suc {n = b} {m = a} (_ → ih) ↦
      add_suc (suc a - suc b) b then under suc ((λ ι. (Sub.suc-suc a b ι) + b) then ih)
]

abbrev pub zero_sub : (a : ℕ) → Path ℕ (zero - a) zero
zero_sub zero = Sub.zero zero
zero_sub (suc a) = Sub.zero-suc a

abbrev pub sub_none : {a b : ℕ} → a ≤ b → Path ℕ (a - b) zero
sub_none h = elim h as (λ a b _. Path ℕ (a - b) zero) [
  | zero-le {n = b} ↦ zero_sub b
  | suc-le-suc {n = a} {m = b} (_ → ih) ↦ Sub.suc-suc a b then ih
]

pub sub_cases : (a b : ℕ) (G : Type 0)
    → (b ≤ a → Path ℕ (a - b + b) a → G)
    → (a ≤ b → Path ℕ (a - b) zero → G)
    → G
sub_cases a b G l r = either b a G (λ h. l h (sub_add h)) λ h. r h (sub_none h)

-- (cases that do not overlap, here and below: where the first is known to hold, the second closes at once)
pub sub_split : (a b : ℕ) (G : Type 0)
    → (b ≤ a → Path ℕ (a - b + b) a → G)
    → (a < b → Path ℕ (a - b) zero → G)
    → G
sub_split a b G l r = le_cases b a G (λ h. l h (sub_add h)) λ h. r h (sub_none (le_of_lt a b h))

abbrev pub min_zero : (a : ℕ) → Path ℕ (min a zero) zero
min_zero zero = Min.zero zero
min_zero (suc a) = Min.suc-zero a

abbrev pub max_zero : (a : ℕ) → Path ℕ (max a zero) a
max_zero zero = Max.zero zero
max_zero (suc a) = Max.suc-zero a

abbrev pub min_max : {a b : ℕ}
    → a ≤ b
    → Path ℕ (min a b) a × Path ℕ (min b a) a × Path ℕ (max a b) b × Path ℕ (max b a) b
min_max h =
    elim h
      as (λ a b _.
        Path ℕ (min a b) a × Path ℕ (min b a) a × Path ℕ (max a b) b × Path ℕ (max b a) b) [
          | zero-le {n = b} ↦ (Min.zero b, min_zero b, Max.zero b, max_zero b)
          | suc-le-suc {n = a} {m = b} (_ → ih) ↦ (Min.suc-suc a b then λ ι. suc (ih.0 ι),
              Min.suc-suc b a then λ ι. suc (ih.1 ι), Max.suc-suc a b then λ ι. suc (ih.2 ι),
              Max.suc-suc b a then under suc ih.3)
        ]

pub min_cases :
    (a b : ℕ) (G : Type 0) → (a ≤ b → Path ℕ (min a b) a → G) → (b ≤ a → Path ℕ (min a b) b → G) → G
min_cases a b G l r = either a b G (λ h. l h (min_max h).0) λ h. r h (min_max h).1

pub max_cases :
    (a b : ℕ) (G : Type 0) → (a ≤ b → Path ℕ (max a b) b → G) → (b ≤ a → Path ℕ (max a b) a → G) → G
max_cases a b G l r = either a b G (λ h. l h (min_max h).2) λ h. r h (min_max h).3

pub min_split :
    (a b : ℕ) (G : Type 0) → (a ≤ b → Path ℕ (min a b) a → G) → (b < a → Path ℕ (min a b) b → G) → G
min_split a b G l r = le_cases a b G (λ h. l h (min_max h).0) λ h. r h (min_max (le_of_lt b a h)).1

pub max_split :
    (a b : ℕ) (G : Type 0) → (a ≤ b → Path ℕ (max a b) b → G) → (b < a → Path ℕ (max a b) a → G) → G
max_split a b G l r = le_cases a b G (λ h. l h (min_max h).2) λ h. r h (min_max (le_of_lt b a h)).3

-- Division. The helpers stand at place `k` of a block of `suc m` places, with `j` to go and `q` blocks done.

abbrev pub moved : (n x : ℕ) → Path ℕ (n + suc x) (suc n + x)
moved n x = add_suc n x then back (Add.suc n x)

abbrev pub helpers : (m n q k j : ℕ)
    → Path ℕ (k + j) m
    → Path ℕ (suc m * div_helper q m n j + mod_helper k m n j) (n + (k + suc m * q))
      × mod_helper k m n j ≤ m
helpers m zero q k j e = (add_comm (suc m * q) k then back (Add.zero (k + suc m * q)),
    le_by (λ _. k) (back e) (le_sum k j))
helpers m (suc n) q k zero e =
    let h = helpers m n (suc q) zero m (Add.zero m) in
    let x = suc m * q in
    (h.0
        then under (λ y. n + y)
            (Add.zero (suc m * suc q)
              then mul_suc (suc m) q
              then Add.suc m x
              then under (λ y. suc (y + x)) (back e then add_zero k))
        then moved n (k + x),
      h.1)
helpers m (suc n) q k (suc j) e =
    let h = helpers m n q (suc k) j (back (moved k j) then e) in
    (h.0 then (λ ι. n + (Add.suc k (suc m * q) ι)) then moved n (k + suc m * q), h.1)

pub div_fact : (a k : ℕ) → Path ℕ (suc k * (a / suc k) + a % suc k) a
div_fact a k =
    (λ i. suc k * Div.suc a k i + Mod.suc a k i)
    then (helpers k a zero zero k (Add.zero k)).0
    then under (λ x. a + x) (Add.zero (suc k * zero) then mul_zero (suc k))
    then add_zero a

pub mod_fact : (a k : ℕ) → a % suc k < suc k
mod_fact a k = not-le (suc k) (a % suc k) λ h.
    not_both k (a % suc k) h (le_by (Mod.suc a k) (λ _. k) (helpers k a zero zero k (Add.zero k)).1)

pub div_any : (a b : ℕ) → Path ℕ (b * (a / b) + a % b) a
div_any a zero = (λ i. Mul.zero (a / zero) i + Mod.zero a i) then Add.zero a
div_any a (suc k) = div_fact a k

pub mod_cases : (a b : ℕ) (G : Type 0)
    → (Path ℕ b zero → Path ℕ (a / b) zero → Path ℕ (a % b) a → G)
    → (a % b < b → a / b ≤ a → G)
    → G
mod_cases a zero G l r = l (λ _. zero) (Div.zero a) (Mod.zero a)
mod_cases a (suc k) G l r =
    let q = a / suc k in
    r (mod_fact a k) (
      le_by (λ _. q)
        (back (div_fact a k)
          then (λ ι. (Mul.suc k q ι) + a % suc k)
          then add_assoc q (k * q) (a % suc k))
        (le_sum q (k * q + a % suc k)))

-- Powers.

pub pow_none : (c : ℕ) → Path ℕ (c ^ zero) one
pow_none c = Pow.zero c

pub pow_step : (c k : ℕ) → Path ℕ (c ^ suc k) (c * c ^ k)
pow_step c k = Pow.suc c k then mul_comm (c ^ k) c

pub pow_sum : (c a b : ℕ) → Path ℕ (c ^ (a + b)) (c ^ a * c ^ b)
pow_sum c zero b =
    (λ ι. c ^ (Add.zero b ι)) then back ((λ ι. (Pow.zero c ι) * c ^ b) then one_mul (c ^ b))
pow_sum c (suc a) b =
    (λ ι. c ^ (Add.suc a b ι))
    then pow_step c (a + b)
    then (λ ι. c * (pow_sum c a b ι))
    then back ((λ ι. (pow_step c a ι) * c ^ b) then mul_assoc c (c ^ a) (c ^ b))

abbrev pub pow_above : (c k : ℕ) → one ≤ suc c ^ k
pow_above c zero = le_of_eq (back (Pow.zero (suc c)))
pow_above c (suc k) =
    let x = suc c ^ k in
    le_then one x (suc c ^ suc k) (pow_above c k)
      (le_by (λ _. x) (pow_step (suc c) k then Mul.suc c x) (le_sum x (c * x)))

pub pow_pos : (c k : ℕ) → one ≤ suc c ^ k
pow_pos c k = by_contra one (suc c ^ k) λ h. not_both (suc c ^ k) one h (pow_above c k)

-- Reflection. An `Ex` is a number over atoms, which `ρ` gives by their keys.

pub data Ex : Type 0 where
  num : ℕ → Ex
  at : ℕ → Ex
  up : Ex → Ex
  add : Ex → Ex → Ex
  mul : Ex → Ex → Ex

-- A search tree from keys to atoms. It is data, so that proofs at equal atoms are congruent terms.
pub data Atoms : Type 0 where
  leaf : ℕ → Atoms
  fork : ℕ → ℕ → Atoms → Atoms → Atoms

abbrev pub look : Atoms → ℕ → ℕ
look ρ i = elim ρ as (λ _. ℕ) [
  | leaf x ↦ x
  | fork k x (_ → l) (_ → r) ↦ elim (compare i k) as (λ _. ℕ) [
    | Ordering.lt ↦ l
    | Ordering.eq ↦ x
    | Ordering.gt ↦ r
  ]
]

abbrev pub ev : Atoms → Ex → ℕ
ev ρ e = elim e as (λ _. ℕ) [
  | num n ↦ n
  | at i ↦ look ρ i
  | up (_ → h) ↦ suc h
  | add (_ → g) (_ → h) ↦ g + h
  | mul (_ → g) (_ → h) ↦ g * h
]

-- A product of atoms, by their keys in order.
pub data Mono : Type 0 where
  unit : Mono
  times : ℕ → Mono → Mono

abbrev pub val : Atoms → Mono → ℕ
val ρ m = elim m as (λ _. ℕ) [ unit ↦ one | times i (_ → h) ↦ look ρ i * h ]

abbrev pub ins : ℕ → Mono → Mono
ins i m = elim m as (λ _. Mono) [
  | unit ↦ times i unit
  | times j (n → h) ↦ elim (compare i j) as (λ _. Mono) [
    | Ordering.lt ↦ times i (times j n)
    | Ordering.eq ↦ times i (times j n)
    | Ordering.gt ↦ times j h
  ]
]

abbrev pub ins_val : (ρ : Atoms) (i : ℕ) (m : Mono) → Path ℕ (val ρ (ins i m)) (look ρ i * val ρ m)
ins_val ρ i m = elim m as (λ m. Path ℕ (val ρ (ins i m)) (look ρ i * val ρ m)) [
  | unit ↦ λ _. look ρ i * one
  | times j (n → h) ↦
      elim (compare i j)
        as (λ o.
          Path ℕ
            (val ρ (elim o as (λ _. Mono) [
              | Ordering.lt ↦ times i (times j n)
              | Ordering.eq ↦ times i (times j n)
              | Ordering.gt ↦ times j (ins i n)
            ]))
            (look ρ i * (look ρ j * val ρ n))) [
              | Ordering.lt ↦ λ _. look ρ i * (look ρ j * val ρ n)
              | Ordering.eq ↦ λ _. look ρ i * (look ρ j * val ρ n)
              | Ordering.gt ↦ (λ ι. look ρ j * (h ι)) then mul_swap (look ρ j) (look ρ i) (val ρ n)
            ]
]

abbrev pub order : Mono → Mono → Ordering
order m n =
    (elim m as (λ _. Mono → Ordering) [
      | unit ↦ λ n. elim n as (λ _. Ordering) [ unit ↦ Ordering.eq | times j _ ↦ Ordering.lt ]
      | times i (_ → h) ↦ λ n. elim n as (λ _. Ordering) [
        | unit ↦ Ordering.gt
        | times j n ↦ elim (compare i j) as (λ _. Ordering) [
          | Ordering.lt ↦ Ordering.lt
          | Ordering.eq ↦ h n
          | Ordering.gt ↦ Ordering.gt
        ]
      ]
    ])
      n

abbrev pub IfSame : ℕ → ℕ → Ordering → Type 0
IfSame a b o = elim o as (λ _. Type 0) [
  | Ordering.lt ↦ Unit {0}
  | Ordering.eq ↦ Path ℕ a b
  | Ordering.gt ↦ Unit {0}
]

abbrev pub order_val : (ρ : Atoms) (m n : Mono) → IfSame (val ρ m) (val ρ n) (order m n)
order_val ρ unit unit = λ _. one
order_val ρ unit (times j n) = tt
order_val ρ (times i m) unit = tt
order_val ρ (times i m) (times j n) =
    let x = look ρ i * val ρ m in
    let y = look ρ j * val ρ n in
    (elim (compare i j)
        as (λ o.
          Says i j o
          → IfSame x y (elim o as (λ _. Ordering) [
            | Ordering.lt ↦ Ordering.lt
            | Ordering.eq ↦ order m n
            | Ordering.gt ↦ Ordering.gt
          ])) [
            | Ordering.lt ↦ λ _. tt
            | Ordering.eq ↦ λ e.
                (elim (order m n) as (λ o. IfSame (val ρ m) (val ρ n) o → IfSame x y o) [
                  | Ordering.lt ↦ λ _. tt
                  | Ordering.eq ↦ λ p k. look ρ (e k) * p k
                  | Ordering.gt ↦ λ _. tt
                ])
                  (order_val ρ m n)
            | Ordering.gt ↦ λ _. tt
          ])
      (says i j)

-- A search tree from products to two coefficients, of the left side and of the right. Of a product the first key stands apart, one up,
-- so that most comparisons are of two numerals; 0 stands there for the product of nothing.
pub data Tally : Type 0 where
  tip : Tally
  node : Tally → ℕ → Mono → ℕ → ℕ → Tally → Tally

abbrev pub put : ℕ → ℕ → ℕ → Mono → Tally → Tally
put a b i m t = elim t as (λ _. Tally) [
  | tip ↦ node tip i m a b tip
  | node (l → hl) j n c d (r → hr) ↦ elim (compare i j) as (λ _. Tally) [
    | Ordering.lt ↦ node hl j n c d r
    | Ordering.eq ↦ elim (order m n) as (λ _. Tally) [
      | Ordering.lt ↦ node hl j n c d r
      | Ordering.eq ↦ node l j n (a + c) (b + d) r
      | Ordering.gt ↦ node l j n c d hr
    ]
    | Ordering.gt ↦ node l j n c d hr
  ]
]

abbrev pub put_all : ℕ → ℕ → Mono → Tally → Tally
put_all a b m t = elim m as (λ _. Tally) [
  | unit ↦ put a b zero unit t
  | times i n ↦ put a b (suc i) n t
]

-- `f` at each product of `m * e`, multiplied out.
abbrev pub each : Ex → (ℕ → ℕ → Mono → Tally → Tally) → ℕ → ℕ → Mono → Tally → Tally
each e f a b m t =
    (elim e as (λ _. (ℕ → ℕ → Mono → Tally → Tally) → ℕ → ℕ → Mono → Tally → Tally) [
      | num n ↦ λ f a b m t. f (a * n) (b * n) m t
      | at i ↦ λ f a b m t. f a b (ins i m) t
      | up (_ → h) ↦ λ f a b m t. f a b m (h f a b m t)
      | add (_ → g) (_ → h) ↦ λ f a b m t. g f a b m (h f a b m t)
      | mul (_ → g) (_ → h) ↦ λ f a b m t. g (h f) a b m t
    ])
      f a b m t

-- The same outside products, where it is quicker.
abbrev pub tally : Ex → ℕ → ℕ → Tally → Tally
tally e a b t =
    (elim e as (λ _. Tally → Tally) [
      | num n ↦ λ t. put (a * n) (b * n) zero unit t
      | at i ↦ λ t. put a b (suc i) unit t
      | up (_ → h) ↦ λ t. put a b zero unit (h t)
      | add (_ → g) (_ → h) ↦ λ t. g (h t)
      | mul x y ↦ λ t. each x (each y put_all) a b unit t
    ])
      t

abbrev pub tallied : ℕ → ℕ → Ex → Ex → Tally → Tally
tallied c d x y t = tally x c d (tally y d c t)

abbrev pub gap : (ℕ → ℕ → ℕ) → Tally → ℕ
gap d t = elim t as (λ _. ℕ) [ tip ↦ zero | node (_ → hl) i m a b (_ → hr) ↦ d a b + (hl + hr) ]

abbrev pub first : Atoms → ℕ → ℕ
first ρ k = elim k as (λ _. ℕ) [ zero ↦ one | suc i ↦ look ρ i ]

-- The side that `s` picks.
abbrev pub side : Atoms → (ℕ → ℕ → ℕ) → Tally → ℕ
side ρ s t = elim t as (λ _. ℕ) [
  | tip ↦ zero
  | node (_ → hl) i m a b (_ → hr) ↦ s a b * (first ρ i * val ρ m) + (hl + hr)
]

abbrev pub Picks : (ℕ → ℕ → ℕ) → Type 0
Picks s =
    ((a b c d : ℕ) → Path ℕ (s (a + c) (b + d)) (s a b + s c d))
    × ((a b n : ℕ) → Path ℕ (s (a * n) (b * n)) (s a b * n))

abbrev pub beside : (x : ℕ) {a b : ℕ} → Path ℕ a b → Path ℕ (x + a) (x + b)
beside x p = λ i. x + p i

-- `g` adds `x` to the side.
abbrev pub Adds : Atoms → (ℕ → ℕ → ℕ) → (Tally → Tally) → ℕ → Type 0
Adds ρ s g x = (t : Tally) → Path ℕ (side ρ s (g t)) (x + side ρ s t)

abbrev pub adds_as : (ρ : Atoms) (s : ℕ → ℕ → ℕ) (g : Tally → Tally) {x y : ℕ}
    → Path ℕ x y
    → Adds ρ s g x
    → Adds ρ s g y
adds_as ρ s g e p t = p t then λ ι. e ι + side ρ s t

abbrev pub adds_both : (ρ : Atoms) (s : ℕ → ℕ → ℕ) (g h : Tally → Tally) (x y : ℕ)
    → Adds ρ s g x
    → Adds ρ s h y
    → Adds ρ s (λ t. g (h t)) (x + y)
adds_both ρ s g h x y p q t = p (h t) then beside x (q t) then back (add_assoc x y (side ρ s t))

abbrev pub put_side : (ρ : Atoms) (s : ℕ → ℕ → ℕ)
    → Picks s
    → (a b i : ℕ) (m : Mono) → Adds ρ s (put a b i m) (s a b * (first ρ i * val ρ m))
put_side ρ s picks a b i m t =
    let k = s a b in
    let x = k * (first ρ i * val ρ m) in
    elim t as (λ t. Path ℕ (side ρ s (put a b i m t)) (x + side ρ s t)) [
      | tip ↦ beside x (Add.zero zero)
      | node (l → hl) j n c d (r → hr) ↦
          let L = side ρ s l in
          let R = side ρ s r in
          let v = first ρ j * val ρ n in
          let y = s c d * v in
          let lower = node (put a b i m l) j n c d r in
          let here = node l j n (a + c) (b + d) r in
          let upper = node l j n c d (put a b i m r) in
          let Holds : Tally → Type 0 = λ u. Path ℕ (side ρ s u) (x + (y + (L + R))) in
          let below : Holds lower =
            beside y ((λ e. hl e + R) then add_assoc x L R) then add_swap y x (L + R) in
          let above : Holds upper =
            beside y (beside L hr then add_swap L x R) then add_swap y x (L + R) in
          let tied : Ordering → Tally = λ o. elim o as (λ _. Tally) [
            | Ordering.lt ↦ lower
            | Ordering.eq ↦ here
            | Ordering.gt ↦ upper
          ] in
          (elim (compare i j)
              as (λ o.
                Says i j o
                → Holds (elim o as (λ _. Tally) [
                  | Ordering.lt ↦ lower
                  | Ordering.eq ↦ tied (order m n)
                  | Ordering.gt ↦ upper
                ])) [
                  | Ordering.lt ↦ λ _. below
                  | Ordering.eq ↦ λ p.
                      (elim (order m n) as (λ o. IfSame (val ρ m) (val ρ n) o → Holds (tied o)) [
                        | Ordering.lt ↦ λ _. below
                        | Ordering.eq ↦ λ q.
                            under (λ z. z + (L + R))
                              ((λ e. picks.0 a b c d e * v)
                                then add_mul k (s c d) v
                                then back λ e. k * (first ρ (p e) * q e) + y)
                            then add_assoc x y (L + R)
                        | Ordering.gt ↦ λ _. above
                      ])
                        (order_val ρ m n)
                  | Ordering.gt ↦ λ _. above
                ])
            (says i j)
    ]

-- `f` adds `w * m`, so many times.
abbrev pub Weighs : Atoms → (ℕ → ℕ → ℕ) → (ℕ → ℕ → Mono → Tally → Tally) → ℕ → Type 0
Weighs ρ s f w = (a b : ℕ) (m : Mono) → Adds ρ s (f a b m) (s a b * (w * val ρ m))

abbrev pub weighs_both : (ρ : Atoms) (s : ℕ → ℕ → ℕ) (f g : ℕ → ℕ → Mono → Tally → Tally) (x y : ℕ)
    → Weighs ρ s f x
    → Weighs ρ s g y
    → Weighs ρ s (λ a b m t. f a b m (g a b m t)) (x + y)
weighs_both ρ s f g x y p q a b m =
    let k = s a b in
    let v = val ρ m in
    adds_as ρ s (λ t. f a b m (g a b m t))
      (back ((λ ι. k * add_mul x y v ι) then mul_add k (x * v) (y * v)))
      (adds_both ρ s (f a b m) (g a b m) (k * (x * v)) (k * (y * v)) (p a b m) (q a b m))

abbrev pub each_side : (ρ : Atoms) (s : ℕ → ℕ → ℕ)
    → Picks s
    → (e : Ex) (f : ℕ → ℕ → Mono → Tally → Tally) (w : ℕ) → Weighs ρ s f w
    → Weighs ρ s (each e f) (ev ρ e * w)
each_side ρ s picks e =
    elim e
      as (λ e.
        (f : ℕ → ℕ → Mono → Tally → Tally) (w : ℕ)
        → Weighs ρ s f w
        → Weighs ρ s (each e f) (ev ρ e * w)) [
          | num n ↦ λ f w h a b m.
              let v = val ρ m in
              let k = s a b in
              adds_as ρ s (f (a * n) (b * n) m)
                ((λ ι. picks.1 a b n ι * (w * v))
                  then mul_assoc k n (w * v)
                  then back λ ι. k * mul_assoc n w v ι)
                (h (a * n) (b * n) m)
          | at i ↦ λ f w h a b m.
              let v = val ρ m in
              adds_as ρ s (f a b (ins i m))
                (under (λ u. s a b * u)
                  ((λ ι. w * ins_val ρ i m ι)
                    then mul_swap w (look ρ i) v
                    then back (mul_assoc (look ρ i) w v)))
                (h a b (ins i m))
          | up (x → g) ↦ λ f w h.
              coe 1 0 (ι. Weighs ρ s (each (up x) f) (Mul.suc (ev ρ x) w ι))
                (weighs_both ρ s f (each x f) w (ev ρ x * w) h (g f w h))
          | add (x → g) (y → g') ↦ λ f w h.
              coe 1 0 (ι. Weighs ρ s (each (add x y) f) (add_mul (ev ρ x) (ev ρ y) w ι)) (
                weighs_both ρ s (each x f) (each y f) (ev ρ x * w) (ev ρ y * w) (g f w h)
                  (g' f w h))
          | mul (x → g) (y → g') ↦ λ f w h.
              coe 1 0 (ι. Weighs ρ s (each (mul x y) f) (mul_assoc (ev ρ x) (ev ρ y) w ι))
                (g (each y f) (ev ρ y * w) (g' f w h))
        ]

abbrev pub tally_side : (ρ : Atoms) (s : ℕ → ℕ → ℕ)
    → Picks s
    → (e : Ex) (a b : ℕ) → Adds ρ s (tally e a b) (s a b * ev ρ e)
tally_side ρ s picks e a b =
    let k = s a b in
    let p = put_side ρ s picks in
    elim e as (λ e. Adds ρ s (tally e a b) (k * ev ρ e)) [
      | num n ↦
          adds_as ρ s (tally (num n) a b)
            ((λ ι. picks.1 a b n ι * mul_one one ι) then mul_one (k * n))
            (p (a * n) (b * n) zero unit)
      | at i ↦ adds_as ρ s (tally (at i) a b) (λ ι. k * mul_one (look ρ i) ι) (p a b (suc i) unit)
      | up (x → g) ↦
          let z = k * ev ρ x in
          adds_as ρ s (tally (up x) a b)
            ((λ ι. k * mul_one one ι + z)
              then (λ ι. mul_one k ι + z)
              then back (mul_suc k (ev ρ x)))
            (adds_both ρ s (put a b zero unit) (tally x a b) (k * (one * one)) z (p a b zero unit)
              g)
      | add (x → g) (y → g') ↦
          adds_as ρ s (tally (add x y) a b) (back (mul_add k (ev ρ x) (ev ρ y)))
            (adds_both ρ s (tally x a b) (tally y a b) (k * ev ρ x) (k * ev ρ y) g g')
      | mul x y ↦
          let z = ev ρ x * ev ρ y in
          adds_as ρ s (tally (mul x y) a b) (under (λ u. k * u) (mul_one (z * one) then mul_one z))
            (each_side ρ s picks (mul x y) put_all one
              (λ a b m. elim m as (λ m. Adds ρ s (put_all a b m) (s a b * (one * val ρ m))) [
                | unit ↦ p a b zero unit
                | times i n ↦
                    adds_as ρ s (put a b (suc i) n)
                      (back λ ι. s a b * one_mul (look ρ i * val ρ n) ι) (p a b (suc i) n)
              ])
              a b unit)
    ]

abbrev pub left : ℕ → ℕ → ℕ
left a b = a

abbrev pub right : ℕ → ℕ → ℕ
right a b = b

abbrev pub picks : Picks left × Picks right
picks = ((λ a b c d _. a + c, λ a b n _. a * n), (λ a b c d _. b + d, λ a b n _. b * n))

abbrev pub no_times : (x z : ℕ) → Path ℕ (zero * x + z) z
no_times x z = (λ ι. Mul.zero x ι + z) then Add.zero z

abbrev pub tallied_sides : (ρ : Atoms) (c d : ℕ) (x y : Ex)
    → Adds ρ left (tallied c d x y) (c * ev ρ x + d * ev ρ y)
      × Adds ρ right (tallied c d x y) (d * ev ρ x + c * ev ρ y)
tallied_sides ρ c d x y =
    let g = tally x c d in
    let h = tally y d c in
    let l = tally_side ρ left picks.0 in
    let r = tally_side ρ right picks.1 in
    (adds_both ρ left g h _ _ (l x c d) (l y d c), adds_both ρ right g h _ _ (r x c d) (r y d c))

abbrev pub none_times : (c x y : ℕ) → Path ℕ (c * x + zero * y) (c * x)
none_times c x y = add_comm (c * x) (zero * y) then no_times y (c * x)

abbrev pub parts_none : (a b : ℕ) → a + b ≤ zero → (a ≤ zero) × (b ≤ zero)
parts_none a b h = (le_then a (a + b) zero (le_sum a b) h,
    le_then b (b + a) zero (le_sum b a) (le_by (add_comm b a) (λ _. zero) h))

abbrev pub gap_sides : (ρ : Atoms) (d s r : ℕ → ℕ → ℕ)
    → ((a b : ℕ) → d a b ≤ zero → s a b ≤ r a b)
    → (t : Tally) → gap d t ≤ zero
    → side ρ s t ≤ side ρ r t
gap_sides ρ d s r f t = elim t as (λ t. gap d t ≤ zero → side ρ s t ≤ side ρ r t) [
  | tip ↦ λ h. h
  | node (x → g) i m a b (y → g') ↦ λ h.
      let p = parts_none (d a b) (gap d x + gap d y) h in
      let q = parts_none (gap d x) (gap d y) p.1 in
      let v = first ρ i * val ρ m in
      add_le_add (le_by (mul_comm (s a b) v) (mul_comm (r a b) v) (le_mul v _ _ (f a b p.0)))
        (add_le_add (g q.0) (g' q.1))
]

abbrev pub le_of_sub : (a b : ℕ) → a - b ≤ zero → a ≤ b
le_of_sub zero b h = zero-le
le_of_sub (suc a) zero h = le_by (back (Sub.zero (suc a))) (λ _. zero) h
le_of_sub (suc a) (suc b) h =
    suc-le-suc (le_of_sub a b (le_by (back (Sub.suc-suc a b)) (λ _. zero) h))

-- Facts with their factors. They are data, so that text which looks at a proof finds nothing to compute in them.
pub data Sum (ρ : Atoms) : Type 0 where
  start : Sum ρ
  le : ℕ → (a b : Ex) → ev ρ a ≤ ev ρ b → Sum ρ → Sum ρ
  eq : ℕ → ℕ → (a b : Ex) → Path ℕ (ev ρ a) (ev ρ b) → Sum ρ → Sum ρ

-- An equation has a factor for each way.
abbrev pub total : (ρ : Atoms) → Tally → Sum ρ → Tally
total ρ u s = elim s as (λ _. Tally) [
  | start ↦ u
  | le c a b _ (_ → t) ↦ tally a c zero (tally b zero c t)
  | eq c d a b _ (_ → t) ↦ tally a c d (tally b d c t)
]

abbrev pub added : (ρ : Atoms) (c d : ℕ) (x y : Ex)
    → c * ev ρ x + d * ev ρ y ≤ d * ev ρ x + c * ev ρ y
    → (t : Tally) → side ρ left t ≤ side ρ right t
    → side ρ left (tallied c d x y t) ≤ side ρ right (tallied c d x y t)
added ρ c d x y h t k = let e = tallied_sides ρ c d x y in le_by (e.0 t) (e.1 t) (add_le_add h k)

abbrev pub added_le : (ρ : Atoms) (c : ℕ) (a b : Ex)
    → ev ρ a ≤ ev ρ b
    → (t : Tally) → side ρ left t ≤ side ρ right t
    → side ρ left (tallied c zero a b t) ≤ side ρ right (tallied c zero a b t)
added_le ρ c a b h =
    let x = ev ρ a in
    let y = ev ρ b in
    added ρ c zero a b (le_by (none_times c x y) (no_times x (c * y)) (le_mul c x y h))

abbrev pub holds : (ρ : Atoms) (u : Tally)
    → side ρ left u ≤ side ρ right u
    → (s : Sum ρ) → side ρ left (total ρ u s) ≤ side ρ right (total ρ u s)
holds ρ u p s = elim s as (λ s. side ρ left (total ρ u s) ≤ side ρ right (total ρ u s)) [
  | start ↦ p
  | le c a b h (s → k) ↦ added_le ρ c a b h (total ρ u s) k
  | eq c d a b h (s → k) ↦
      let e = (λ i. c * h i + d * back h i) then add_comm (c * ev ρ b) (d * ev ρ a) in
      added ρ c d a b (le_of_eq e) (total ρ u s) k
]

-- With one more on the right, no coefficient there is above that on the left.
abbrev pub Clashes : Tally → Type 0
Clashes t = gap (λ a b. b - a) (put zero one zero unit t) ≤ zero

abbrev pub refuted : (ρ : Atoms) (t : Tally) → side ρ left t ≤ side ρ right t → Clashes t → ⊥
refuted ρ t p h =
    let L = side ρ left t in
    let R = side ρ right t in
    not_both R (suc R) (le_self (suc R)) (
      le_then (suc R) L R
        (le_by
          (back (
            put_side ρ right picks.1 zero one zero unit t
            then (λ e. (one_mul (one * one) then one_mul one) e + R)
            then Add.suc zero R
            then λ ι. suc (Add.zero R ι)))
          (back (put_side ρ left picks.0 zero one zero unit t then no_times (one * one) L))
          (gap_sides ρ (λ a b. b - a) right left (λ a b. le_of_sub b a) (put zero one zero unit t)
            h))
        p)

pub clash :
    (ρ : Atoms) (s : Sum ρ) → gap (λ a b. b - a) (put zero one zero unit (total ρ tip s)) ≤ zero → ⊥
clash ρ s h = refuted ρ (total ρ tip s) (holds ρ tip zero-le s) h

-- The denial, `c` times, clashes with the facts. They stand outside any function into ⊥, where proofs would not be compared.
-- It is added first, so that the cases of a split share that work.
pub follows : (ρ : Atoms) (c : ℕ) (a b : Ex) (s : Sum ρ)
    → gap
        (λ a b. b - a)
        (put zero one zero unit (total ρ (tally (up b) c zero (tally a zero c tip)) s))
      ≤ zero
    → ev ρ a ≤ ev ρ b
follows ρ c a b s h =
    let u = tallied c zero (up b) a tip in
    by_contra (ev ρ a) (ev ρ b)
      λ k. refuted ρ (total ρ u s) (holds ρ u (added_le ρ c (up b) a k tip zero-le) s) h

pub same : (ρ : Atoms) (a b : Ex)
    → gap (λ a b. a - b + (b - a)) (tallied one zero a b tip) ≤ zero
    → Path ℕ (ev ρ a) (ev ρ b)
same ρ a b h =
    let t = tallied one zero a b tip in
    let d : ℕ → ℕ → ℕ = λ a b. a - b + (b - a) in
    let e = tallied_sides ρ one zero a b in
    let plain : (x : ℕ) → Path ℕ (one * x + zero) x = λ x. add_zero (one * x) then one_mul x in
    let p =
      back (e.0 tip then (λ i. none_times one (ev ρ a) (ev ρ b) i + zero) then plain (ev ρ a)) in
    let q =
      back (e.1 tip then (λ i. no_times (ev ρ a) (one * ev ρ b) i + zero) then plain (ev ρ b)) in
    both_ways (ev ρ a) (ev ρ b)
      (le_by p q
        (gap_sides ρ d left right (λ a b k. le_of_sub a b (parts_none (a - b) (b - a) k).0) t h))
      (le_by q p
        (gap_sides ρ d right left (λ a b k. le_of_sub b a (parts_none (a - b) (b - a) k).1) t h))
