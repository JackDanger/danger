-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A function that other files may call and that matches a constructor ('refl') INSIDE a declared
-- pair: antt has no pattern for a declared record, and the function's argument list must stay.
-- Its clauses go to a new function that takes the pair's fields one by one (src/uncurry.rs)
module PairArg where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

-- (a) the 'refl' equates the pair's first component with the function's own argument m
pick : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) → ℕ → ℕ
pick m (n , refl) k = plus n k

-- (b) three components: the middle one is matched, the last is a variable
mid : (m : ℕ) → Σ′ ℕ (λ n → Σ′ (n ≡ m) (λ _ → ℕ)) → ℕ
mid m (n , refl , j) = plus n (plus j j)

-- (c) the 'refl' stands last and equates the FIRST component with g under a constructor
lamf : (g : ℕ) → Σ′ ℕ (λ f → Σ′ ℕ (λ e → suc f ≡ suc g)) → ℕ
lamf g (f , e , refl) = plus (plus f f) e

data Tag : Set where
  ta tb : Tag

-- (d) two clauses, each with the pair's pattern; a constructor of a plain data type beside 'refl'
two : (m : ℕ) → Σ′ Tag (λ _ → Σ′ ℕ (λ n → n ≡ m)) → ℕ
two m (ta , n , refl) = n
two m (tb , n , refl) = suc (suc n)

-- (e) a 'refl' at an argument AFTER the pair determines the function's own argument m, which
-- Agda then shows as a dot pattern beside the pair
after : (p : Σ′ ℕ (λ _ → Tag)) → (m : ℕ) → fst p ≡ m → ℕ
after (n , ta) m refl = n
after (n , tb) m refl = suc n

-- (f) a caller in the same file, on a pair that is a variable: it goes on calling 'pick'
twice : (m : ℕ) → Σ′ ℕ (λ n → n ≡ m) → ℕ
twice m p = pick m p (pick m p zero)

one three four five : ℕ
one   = suc zero
three = suc (suc one)
four  = suc three
five  = suc four

pick-it : pick three (three , refl) one ≡ four
pick-it = refl

mid-it : mid three (three , refl , one) ≡ five
mid-it = refl

-- f is 1: (1 + 1) + 3 = 5
lamf-it : lamf one (one , three , refl) ≡ five
lamf-it = refl

two-it : two three (ta , three , refl) ≡ three
two-it = refl

two-it′ : two three (tb , three , refl) ≡ five
two-it′ = refl

-- 3 + (3 + 0) = 6
twice-it : twice three (three , refl) ≡ suc five
twice-it = refl

after-it : after (three , tb) three refl ≡ four
after-it = refl
