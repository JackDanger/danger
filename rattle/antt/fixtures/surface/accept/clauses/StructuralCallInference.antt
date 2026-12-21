-- expect: accept
-- nf: total
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (An argument that a call VARIES is written, where it stands before the recursion's argument:
-- `deepen {B = Wrap B}`, `vdeepen {B = Wrap B}`: matches §11.5. A blank whose value is the clause's own may still be left out. Where the
-- words below tell how such a match is compiled, they tell of an earlier compiler.)
-- What a structural call may leave unwritten (matches §11.7, as at any application, s4 §4.11):
-- its level parameters (a hypothesis exists only at the definition's own); an implicit the split
-- generalized into the motive, which the hypothesis takes — inserted as a metavariable and solved
-- by what the other arguments force (`◌++◌`'s none, `◌++ᵥ◌`'s {n} by `ys`, `deepen`'s {B} by the
-- λ's type, where it is NOT the clause's own B: the hypothesis is as general as the motive; `vdeepen`
-- the same through a match at `suc n`); an
-- implicit the hypothesis does not take — the scrutinee's parameter {A}, the rule-2 index {m} of
-- `◌++ᵥ◌` — which is the term the hypothesis has there, the one value the rule admits; and a
-- constructor's implicit field inside the matched argument (`adjacent`'s `cons y ys`, one
-- constructor deep under the nested pattern, and `vlast'`'s — Agda's direct `vlast`), solved when
-- that argument is compared with the hypothesis's instance. `surface-syntax.md` §1.2's `◌++◌` and
-- `length` and §1.3's `◌++ᵥ◌` are verbatim.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

infixr 5 ◌∷◌ ◌++◌
data List {ℓ} (A : Type ℓ) : Type ℓ where
  []  : List A
  ◌∷◌ : A → List A → List A

abbrev ◌++◌ {ℓ} : {A : Type ℓ} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev length {ℓ} : {A : Type ℓ} → List A → ℕ
length = elim [ [] ↦ zero | _ ∷ (_ → n) ↦ suc n ]

data Wrap {ℓ} (B : Type ℓ) : Type ℓ where
  wrap : B → Wrap B

abbrev box {ℓ} : {B : Type ℓ} → B → Wrap B
box b = wrap b

-- the call is at B := Wrap B, read off `λ a. box (g a) : A → Wrap B` (a constructor alone would
-- not say: `wrap (g a)` takes its parameter from the expected type, which is the unknown here)
abbrev deepen {ℓ} : {A B : Type ℓ} → (A → B) → List A → ℕ
deepen g []       = zero
deepen {A} {B} g (x ∷ xs) = suc (deepen {B = Wrap B} (λ a. box (g a)) xs)

-- the same with the implicit written (the clause's confirmation, matches §12.4, meets the level-
-- instantiated `Wrap {ℓ} B` on both sides)
abbrev deepen' {ℓ} : {A B : Type ℓ} → (A → B) → List A → ℕ
deepen' g []               = zero
deepen' {A} {B} g (x ∷ xs) = suc (deepen' {B = Wrap B} (λ a. box (g a)) xs)

data Vec {ℓ} (A : Type ℓ) : ℕ → Type ℓ where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

infixr 5 ◌++ᵥ◌
abbrev ◌++ᵥ◌ {ℓ} : {A : Type ℓ} {m n : ℕ} → Vec A m → Vec A n → Vec A (m + n)
nil         ++ᵥ ys = ys
(cons x xs) ++ᵥ ys = cons x (xs ++ᵥ ys)

-- sums of neighbors: the call is the outer match's hypothesis for its field, which the inner
-- pattern refined to `cons y ys` — written back without the field's {n}
abbrev adjacent : {n : ℕ} → Vec ℕ n → List ℕ
adjacent nil                  = []
adjacent (cons x nil)         = []
adjacent (cons x (cons y ys)) = (x + y) ∷ adjacent (cons y ys)

-- the same under a match at a non-variable index (rule 3, `Vec A (suc n)`): g's replacement is
-- typed over the CALL's {B}, inserted fresh, not the clause's
abbrev vdeepen {ℓ} : {A B : Type ℓ} {n : ℕ} → (A → B) → Vec A (suc n) → ℕ
vdeepen g (cons x nil)         = suc zero
vdeepen {A} {B} g (cons x (cons y ys)) = suc (vdeepen {B = Wrap B} (λ a. box (g a)) (cons y ys))

-- Agda's direct `vlast`: the call's argument is the outer match's field as the inner pattern
-- refined it, `cons y ys`, written back with its {n} left out
abbrev vlast' {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → A
vlast' (cons x nil)         = x
vlast' (cons x (cons y ys)) = vlast' (cons y ys)

-- an implicit indexed by the argument being matched: inserted at the hypothesis's own domain,
-- `Fin n` for the field `n`, not `Fin (suc n)` — and solved by `k`
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

abbrev countDown : (n : ℕ) → {i : Fin n} → (j : Fin n) → Id (Fin n) i j → ℕ
countDown zero    j e = zero
countDown (suc n) j e = elim j [ fz ↦ zero | fs k ↦ suc (countDown n k refl) ]

-- an implicit of the signature PAST the introduced arguments, inserted after the call's last
-- written one (`tagAll xs` is `tagAll xs {m = ?}`, solved by the clause's goal `Tag m`)
data Tag (n : ℕ) : Type 0 where
  tag : Tag n

abbrev tagAll : List ℕ → {m : ℕ} → Tag m
tagAll []       = tag
tagAll (x ∷ xs) = tagAll xs

abbrev v3 : Vec ℕ (suc (suc (suc zero)))
v3 = cons (suc zero) (cons zero (cons (suc (suc zero)) nil))

abbrev sum : List ℕ → ℕ
sum []       = zero
sum (k ∷ ks) = k + sum ks

-- 3 + 2 + (1 + 2) + 2 + 2 + 3 = 15
abbrev total : ℕ
total = length ((zero ∷ []) ++ (zero ∷ zero ∷ []))
      + deepen suc (zero ∷ zero ∷ [])
      + sum (adjacent (v3 ++ᵥ nil))
      + length (adjacent v3)
      + vlast' v3
      + vdeepen suc v3
