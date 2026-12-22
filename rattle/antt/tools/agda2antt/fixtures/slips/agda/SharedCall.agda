-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The same call several times in one right-hand side (src/emit/share.rs): Agda's own term has the
-- copies (it puts a call in place of every use of a destructuring 'let'), and the converter
-- prints the call once, bound by antt's 'let'
module SharedCall where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

-- a function whose result is a pair, called with arguments long enough to be worth a name
spread : ℕ → ℕ → ℕ → ℕ → Σ′ ℕ (λ _ → ℕ)
spread a b c d = plus a (plus b c) , plus d (plus c b)

-- (a) the call's result is taken apart by a 'let': four uses, four copies in Agda's term
both : ℕ → ℕ → ℕ
both x y = let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x)) in plus (plus p q) (plus q p)

both-it : both zero zero ≡ plus (plus (plus (suc (suc (suc zero))) (plus (suc (suc (suc zero))) (suc zero))) (plus (suc zero) (plus (suc zero) (suc (suc (suc zero)))))) (plus (plus (suc zero) (plus (suc zero) (suc (suc (suc zero))))) (plus (suc (suc (suc zero))) (plus (suc (suc (suc zero))) (suc zero))))
both-it = refl

-- (b) a RECURSIVE call taken apart: the structural call stands under the 'let' and is still one
walk : ℕ → ℕ → ℕ → Σ′ ℕ (λ _ → ℕ)
walk zero    a b = a , b
walk (suc n) a b = let (p , q) = walk n (plus a (suc (suc (suc b)))) (plus b (suc (suc (suc a)))) in plus p q , plus q p

walk-it : fst (walk (suc zero) zero zero) ≡ plus (suc (suc (suc zero))) (suc (suc (suc zero)))
walk-it = refl

-- (c) the copies stand under a λ that binds what the call mentions: they are NOT bound at the top
under : ℕ → ℕ → ℕ
under x = λ y → let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x)) in plus p q

under-it : under zero zero ≡ plus (plus (suc (suc (suc zero))) (plus (suc (suc (suc zero))) (suc zero))) (plus (suc zero) (plus (suc zero) (suc (suc (suc zero)))))
under-it = refl

-- (d) a CONSTRUCTOR's application is never bound (antt cannot give it a type without the data
-- type's parameters): the long list stands twice as it is
infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

twice : ℕ → Σ′ (List ℕ) (λ _ → List ℕ)
twice n = (plus n n ∷ (plus n (suc n) ∷ (plus (suc n) n ∷ (plus (suc n) (suc n) ∷ [])))) , (plus n n ∷ (plus n (suc n) ∷ (plus (suc n) n ∷ (plus (suc n) (suc n) ∷ []))))

-- (e) the copies stand under a pattern-matching λ whose PATTERN binds what the call mentions. For a
-- declared record the converter writes one binder for the whole pattern, 'λ r. …', and spells the
-- pattern's variables '(r .fst)', '(r .snd)', under a constructor ('suc') too: the call mentions r
-- through them and must stay under the λ (lifted, antt says "r is not in scope")
ap : (Σ′ ℕ (λ _ → ℕ) → ℕ) → Σ′ ℕ (λ _ → ℕ) → ℕ
ap f t = f t

inside : ℕ → ℕ
inside x = ap (λ { (a , b) → let (p , q) = spread (suc (suc (suc a))) (suc (suc (suc b))) (plus a (suc b)) (plus b (suc a)) in plus p q }) (x , suc x)

-- a = 0, b = 1: spread 3 4 2 2 = 9 , 8
inside-it : inside zero ≡ plus (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
inside-it = refl

-- (f) the pattern binds a name r that its body does not use, and the copies mention nothing that
-- the pattern binds: the call IS bound above the λ, and the 'let' and the λ's binder get different
-- names (here 'let r' and 'λ r′.')
outside : ℕ → ℕ → ℕ
outside x y = ap (λ { (r , b) → let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x)) in plus (plus p q) b }) (zero , suc zero)

-- spread 3 3 1 1 = 7 , 5, and b = 1
outside-it : outside zero zero ≡ plus (plus (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc (suc (suc (suc zero)))))) (suc zero)
outside-it = refl
