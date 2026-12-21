-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- 'refl' inside a declared record's pair pattern in a WHERE-HELPER (not under a 'with'): antt's
-- records have no constructor patterns, and 'refl' must refine the helper's own arguments, so
-- where nothing outside a where-helper's own clause can use it, the converter gives the helper the
-- pair's components as separate arguments, exactly as it does a with-function (src/uncurry.rs;
-- RecordRefl is the with-function's module). Every value below tells exchanged or dropped
-- components apart.
module RecordReflWhere where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

-- a NAME for the non-dependent pair, as libraries have it: the helper's type shows it, not Σ′
infixr 2 _×′_
_×′_ : Set → Set → Set
A ×′ B = Σ′ A (λ _ → B)

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

one two three : ℕ
one   = suc zero
two   = suc one
three = suc two

-- unary numbers want small weights: 4a + 2b + c
w421 : ℕ → ℕ → ℕ → ℕ
w421 a b c = plus (dbl (dbl a)) (plus (dbl b) c)

-- (1) the plain shape, parent NOT recursive (the helper stays a top-level definition): three
-- components of one type at different depths, the equations with the helper's OWN arguments X, Y
-- on the equality's parameter side ('X ≡ dbl x'), which Agda
-- shows as dot patterns BESIDE the pair pattern
pick : (k : ℕ) → ℕ
pick k = go (dbl one) (suc two) (one , two , three , refl , refl)
  where
  go : (X Y : ℕ) → Σ′ ℕ (λ x → Σ′ ℕ (λ y → ℕ ×′ (X ≡ dbl x) ×′ (Y ≡ suc y))) → ℕ
  go ._ ._ (x , y , z , refl , refl) = plus k (w421 x y z)

-- 0 + 4·1 + 2·2 + 3 = 11; x and y exchanged would give 13, y and z 12, x and z 17
pick-it : pick zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
pick-it = refl

-- (2) a pair whose FIRST component is itself a pair bound whole (a variable of record type inside
-- the pattern), and a let in the type
both : ℕ → ℕ
both k = go (plus one two) ((one , two) , refl)
  where
  go : (X : ℕ) → Σ′ (ℕ ×′ ℕ) (λ p → let j = plus (fst p) (snd p) in X ≡ j) → ℕ
  go ._ (p , refl) = plus k (plus (dbl (fst p)) (snd p))

-- 0 + 2·1 + 2 = 4; the components of p exchanged would give 5
both-it : both zero ≡ suc (suc (suc (suc zero)))
both-it = refl

-- (3) the helper calls its parent BACK (a reference cycle: the helper goes under the clause's
-- 'where' and the clause names the hypotheses), and a SIBLING is the helper's only caller
data T : Set where
  lf   : ℕ → T
  node : T → T → T

count : T → ℕ → ℕ
count (lf v)     a = plus (dbl v) a
count (node l r) a = entries (dbl a) (a , refl)
  where
  entry : (X Y : ℕ) → Σ′ ℕ (λ x → Σ′ ℕ (λ y → (X ≡ dbl x) ×′ (Y ≡ suc y))) → ℕ
  entry ._ ._ (x , y , refl , refl) = plus (count l (suc x)) (dbl (count r y))
  entries : (X : ℕ) → Σ′ ℕ (λ x → X ≡ dbl x) → ℕ
  entries X (x , e) = entry X (suc (suc x)) (x , suc x , e , refl)

-- a = 1, so x = 1 and y = 2; l = lf 1, r = lf 2: count l 2 + 2 · count r 2 = 4 + 2 · 6 = 16;
-- l and r exchanged give 6 + 2 · 4 = 14, x and y exchanged count l 3 + 2 · count r 1 = 5 + 10 = 15
count-it : count (node (lf one) (lf two)) one ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))
count-it = refl

-- (4) a definition of an anonymous 'module _' section, which Agda names like a where-helper
-- ('RecordReflWhere._.sect') and lifts over the section's parameter as it lifts a helper over its
-- clause's variables. Its one user passes its own variable first, so nothing in the dump tells it
-- from a where-helper, and it is taken for one (the converter's report names it)
module _ (k : ℕ) where
  sect : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  sect ._ (x , refl) = plus k (dbl x)

uses-sect : ℕ → ℕ
uses-sect k = sect k (plus k one) (one , refl)

-- 2 + 2·1 = 4
uses-sect-it : uses-sect two ≡ suc (suc (suc (suc zero)))
uses-sect-it = refl

-- (5) RecordRefl's with-function with the equality the other way round: the function's own
-- argument y on the equality's PARAMETER side, 'y ≡ dbl x'
InvF : ℕ → Set
InvF y = Σ′ ℕ (λ x → Σ′ ℕ (λ _ → y ≡ dbl x))

halfF : {y : ℕ} → InvF y → ℕ
halfF w with w
... | u , p , refl = plus (dbl u) p

-- y = 4: u = 2, p = 1: 2·2 + 1 = 5; u and p exchanged would not type-check, dropped p gives 4
halfF-it : halfF {dbl two} (two , one , refl) ≡ suc (suc (suc (suc (suc zero))))
halfF-it = refl
