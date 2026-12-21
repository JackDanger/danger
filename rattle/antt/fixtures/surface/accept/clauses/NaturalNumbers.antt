-- expect: accept
-- nf: comm-two-two
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`+-comm` writes its motive, `elim m as (λ x. x + n ≡ n + x)`: an `elim` on a variable in
-- scope does not refine its goal: matches §12.3; reject/clauses/AnElimWhoseGoalMustFollowItsScrutinee. docs/surface-syntax.md §1.1
-- changes with it.)
-- docs/surface-syntax.md §1.1 verbatim:
-- ℕ and ◌+◌ by clauses (sugar for the eliminator with the second argument generalized, §2.3),
-- `pred` as an `elim` λ (rule 1), +-idr and +-suc with named induction hypotheses `(m → h)`,
-- +-comm by `elim m` on a variable scrutinee (rule 2: m is abstracted in the goal, n stays
-- free), Bool and ◌≤?◌ splitting the first argument and then, under suc, the second. `decide≤`
-- and the `mutual` Even/Odd pair of §1.1 are held back. The path vocabulary the page
-- assumes "from a small library" comes first, in §1.6's own words.
--   The pinned normal form: at closed numerals every hcom that `sym` and `◌∙◌` produce is at ℕ,
-- under one interval binder, with both tubes live and cap and tubes the same numeral, so the
-- structural rule at a plain sort (composition computes through a shared constructor,
-- docs/kernel/kan-data.md "Composition") fires down to zero: `+-comm two two` is the constant
-- path at four.
abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = PathP (λ _. A) a b         -- an implicit given by name; a path constructor's  base ≡ base
                                             --   is literally (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ i. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]     -- by composition: cap a, faces p and a

infixr 30 ◌∙◌
abbrev ◌∙◌ {ℓ} : {A : Type ℓ} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
◌∙◌ {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)            -- clauses are sugar for elim (§2.3); the call  m + n  is m's hypothesis at n

abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]                    -- elim as a λ: checked against (x : ℕ) → ℕ

abbrev +-idr : (m : ℕ) → m + zero ≡ m
+-idr = elim [ zero ↦ refl | suc (m → h) ↦ ap suc h ]      -- (m → h) names the induction hypothesis h

abbrev +-suc : (m n : ℕ) → m + suc n ≡ suc (m + n)
+-suc = elim [ zero ↦ λ n. refl | suc (m → h) ↦ λ n. ap suc (h n) ]

abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm m n = elim m as (λ x. x + n ≡ n + x)
  [ zero        ↦ sym (+-idr n)     --   λ x. x + n ≡ n + x  (n stays free);  goal here: n ≡ n + zero
  | suc (k → h) ↦ ap suc h ∙ sym (+-suc n k) ]   -- h : k + n ≡ n + k;  goal: suc (k + n) ≡ n + suc k

data Bool : Type 0 where
  true false : Bool

infix 5 ◌≤?◌
abbrev ◌≤?◌ : ℕ → ℕ → Bool
zero  ≤? n     = true
suc m ≤? zero  = false
suc m ≤? suc n = m ≤? n            -- split on the first argument, then (under suc) on the second

abbrev two : ℕ
two = suc (suc zero)

abbrev comm-two-two : two + two ≡ two + two
comm-two-two = +-comm two two
