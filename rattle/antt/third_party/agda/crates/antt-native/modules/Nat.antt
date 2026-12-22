-- Copyright (c) 2021 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Gabriel Ebner, Robin Arnez
-- Modified by Anthropic, 2026-12-15

-- The `nat` extension's module: the natural numbers it makes native.
-- An ORDINARY checked module: the kernel admits every
-- declaration below as it admits a user's, and these definitions are what each operation
-- MEANS. What `--allow-native-ext nat` adds is underneath: a closed constructor term of ℕ is a
-- native numeral (`suc 4` evaluates to `5`), and each operation marked (native) takes the extension's answer
-- when its arguments are numerals. On anything else it is stuck: it is shut, so that it never runs by its
-- clauses, one layer for each unit of a number. Each clause is exported as a lemma, in a child module named after the operation
-- (`add.suc`, in Nat/add.antt; a lone lemma stands here, `bit_and-bitwise`), and every other law is proved from those. A file reaches the module
-- by `from Prim.Native.Nat use …`, where the extension is enabled. It has the numbers, operations and types
-- of `std.Nat` (one two three pred + * - / % ^ min max ≤ < ∣ Fin), under its names and fixities, and six operations on
-- binary digits (bit_and bit_or bit_xor shift_left shift_right log2). The lemmas are in `native.Nat`, the deciders and the recursors in `native.Decide`,
-- and `Fin.zero` and `Fin.succ` in `native.Fin`.
-- A file that needs a unary ℕ beside this one renames on its `from` line, `use ℕ as ℕᴺ, suc as sucᴺ, …`.
-- Keep the constructors' ORDER and arities: the extension peels and builds numerals by position
-- (zero = #0, suc = #1), and answers a comparison by position too (Ordering.lt = #0, Ordering.eq = #1,
-- Ordering.gt = #2).

pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

-- one, two and three, as `std.Nat` names them
abbrev pub one : ℕ
one = suc zero

abbrev pub two : ℕ
two = suc one

abbrev pub three : ℕ
three = suc two

-- For the compiler of matches, which finds them by these names: an equation between
-- two numerals gives up the `suc`s that they share in one step. `layers.heads` and `layers.same` unfold to the single steps. They stand in Nat/layers.antt.
abbrev pub layers : ℕ → ℕ → ℕ
layers n x = elim n as (λ _. ℕ) [ zero ↦ x | suc (m → h) ↦ suc h ]

infixl 65 ◌+◌ ◌-◌
infixl 70 ◌*◌ ◌/◌ ◌%◌
infixr 75 ◌^◌
-- (native) addition and multiplication, by recursion on the first argument
pub ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

pub ◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + m * n

-- (native) truncated subtraction: m - n is m − n, or zero when n exceeds m
pub ◌-◌ : ℕ → ℕ → ℕ
m - zero = m
zero - suc n = zero
suc m - suc n = m - n

-- the predecessor, with pred zero = zero. Not native: at a numeral it peels one layer.
abbrev pub pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

-- (native) minimum and maximum, by `std.Nat`'s clauses
pub min : ℕ → ℕ → ℕ
min zero m = zero
min (suc n) zero = zero
min (suc n) (suc m) = suc (min n m)

pub max : ℕ → ℕ → ℕ
max zero m = m
max (suc n) zero = suc n
max (suc n) (suc m) = suc (max n m)

-- (native) power, by recursion on the exponent; n ^ zero is one, for zero too
pub ◌^◌ : ℕ → ℕ → ℕ
n ^ zero = suc zero
n ^ suc m = n ^ m * n

-- (native) three-way comparison, by double recursion. Equality and order into a library's own
-- booleans are one match on its answer.
pub data Ordering : Type 0 where
  lt eq gt : Ordering

pub compare : ℕ → ℕ → Ordering
compare zero zero = Ordering.eq
compare zero (suc n) = Ordering.lt
compare (suc m) zero = Ordering.gt
compare (suc m) (suc n) = compare m n

-- The order as a type of proofs, with `std.Nat`'s two constructors. A proof written
-- out with them is as long as the smaller number. At large numerals, take one from `compare`'s
-- answer instead, by lib/native's lemma `le_by_compare`. n < m is suc n ≤ m.
infix 50 ◌≤◌ ◌<◌
pub data ◌≤◌ : ℕ → ℕ → Type 0 where
  zero-le : {n : ℕ} → zero ≤ n
  suc-le-suc : {n m : ℕ} → n ≤ m → suc n ≤ suc m

abbrev pub ◌<◌ : ℕ → ℕ → Type 0
n < m = suc n ≤ m

-- the numbers below n, each with the proof that it is
abbrev pub Fin : ℕ → Type 0
Fin n = (i : ℕ) × (i < n)

-- Divisibility, in `std.Nat`'s words: there merely is a c with a path from b to a * c. The
-- path type is written out, since this module imports nothing. It unfolds to what `b ≡ a * c` does.
infix 50 ◌∣◌
abbrev pub ◌∣◌ : ℕ → ℕ → Type 0
a ∣ b = ∥ ((c : ℕ) × ((i : 𝕀) → ℕ [ i = 0 ↦ b | i = 1 ↦ a * c ])) ∥₁

-- (native) quotient and remainder, by structural recursion (Agda's div-helper and mod-helper,
-- Data.Nat.Base): k counts the completed blocks of size m+1 (resp. the position in the current
-- block) while n runs down and j cycles through the block. Division by zero is TOTALIZED as
-- quotient zero and remainder the dividend (Lean's and Rocq's convention), so that
-- n ≡ n % d + d * (n / d) for every d. The two helpers are exported: a proof about / or % goes by
-- induction on them.
abbrev pub div_helper : ℕ → ℕ → ℕ → ℕ → ℕ
div_helper k m zero j = k
div_helper k m (suc n) zero = div_helper (suc k) m n m
div_helper k m (suc n) (suc j) = div_helper k m n j

abbrev pub mod_helper : ℕ → ℕ → ℕ → ℕ → ℕ
mod_helper k m zero j = k
mod_helper k m (suc n) zero = mod_helper zero m n m
mod_helper k m (suc n) (suc j) = mod_helper (suc k) m n j

pub ◌/◌ : ℕ → ℕ → ℕ
n / zero = zero
n / suc m = div_helper zero m n m

pub ◌%◌ : ℕ → ℕ → ℕ
n % zero = n
n % suc m = mod_helper zero m n m

-- both at once: an ordinary definition over the two
abbrev pub divmod : ℕ → ℕ → ℕ × ℕ
divmod n d = (n / d, n % d)

-- (native) and, or and exclusive or of the binary digits, lowest first. `f` is the operation on two digits, and `z b` the
-- result once the first number has run out. The recursion is on a count of digits to go, for which the first number
-- serves: it has no more digits than that.
abbrev pub digits : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
digits z f zero a b = z b
digits z f (suc n) zero b = z b
digits z f (suc n) (suc a) b =
    digits z f n (suc a / two) (b / two) * two + f (suc a % two) (b % two)

abbrev pub bitwise : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
bitwise z f a b = digits z f a a b

-- exclusive or of two digits: 0 if they are the same, else 1
abbrev pub differ : ℕ → ℕ → ℕ
differ zero y = y
differ (suc x) zero = suc x
differ (suc x) (suc y) = differ x y

pub bit_and : ℕ → ℕ → ℕ
bit_and a b = bitwise (λ b. zero) min a b

abbrev pub bit_and-bitwise :
    (a b : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ bit_and a b | i = 1 ↦ bitwise (λ b. zero) min a b ]
unfolding bit_and
bit_and-bitwise a b = λ _. bitwise (λ b. zero) min a b

pub bit_or : ℕ → ℕ → ℕ
bit_or a b = bitwise (λ b. b) max a b

abbrev pub bit_or-bitwise :
    (a b : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ bit_or a b | i = 1 ↦ bitwise (λ b. b) max a b ]
unfolding bit_or
bit_or-bitwise a b = λ _. bitwise (λ b. b) max a b

pub bit_xor : ℕ → ℕ → ℕ
bit_xor a b = bitwise (λ b. b) differ a b

abbrev pub bit_xor-bitwise :
    (a b : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ bit_xor a b | i = 1 ↦ bitwise (λ b. b) differ a b ]
unfolding bit_xor
bit_xor-bitwise a b = λ _. bitwise (λ b. b) differ a b

-- (native) shifts of the binary digits. The extension does not compute the power.
pub shift_left : ℕ → ℕ → ℕ
shift_left n k = n * two ^ k

abbrev pub shift_left-mul : (n k : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ shift_left n k | i = 1 ↦ n * two ^ k ]
unfolding shift_left
shift_left-mul n k = λ _. n * two ^ k

pub shift_right : ℕ → ℕ → ℕ
shift_right n k = n / two ^ k

abbrev pub shift_right-div : (n k : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ shift_right n k | i = 1 ↦ n / two ^ k ]
unfolding shift_right
shift_right-div n k = λ _. n / two ^ k

-- (native) how often a number can be halved before it is below two; log2 zero is zero. The recursion is on a count of
-- halvings to go, for which the number serves.
abbrev pub halvings : ℕ → ℕ → ℕ
halvings zero n = zero
halvings (suc f) zero = zero
halvings (suc f) (suc zero) = zero
halvings (suc f) (suc (suc n)) = suc (halvings f (suc (suc n) / two))

pub log2 : ℕ → ℕ
log2 n = halvings n n

abbrev pub log2-halvings : (n : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ log2 n | i = 1 ↦ halvings n n ]
unfolding log2
log2-halvings n = λ _. halvings n n
