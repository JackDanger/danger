-- expect: accept
-- nf: total
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Constructor patterns INSIDE tuple patterns (matches §8.1 "Tuple patterns are expanded
-- on the spot: `x /? (p , q)` … becomes … constraints `x₀ /? p, x₁ /? q`" with p, q any patterns;
-- built as the untuple node — the `×` type's eliminator derived from its η: where the
-- tree needs a tuple's components, to split one or at the clause's leaf, the argument is taken
-- apart into fresh component variables and every entry that depends on it is restated over the
-- tuple of them). The components of an argument count as arguments (top-level places): a later
-- split generalizes them and a structural call passes them one by one, so a function on a pair is
-- its curried self (matches §5.1, §11.2 as built).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

-- a dependent elimination through the pair: each clause is checked at ITS tuple — the goal
-- `P p` becomes `P (true , b)`, which computes — so the motive of the split on the first
-- component must abstract it out of `P p`, which it can only once `p` is the tuple of variables
abbrev P : Bool × Bool → Type 0
P (true , _)  = ℕ
P (false , _) = Bool

abbrev dep : (p : Bool × Bool) → P p
dep (true , b)  = suc zero
dep (false , b) = b

-- structural recursion through a component, the sibling component VARIED in the call: the
-- hypothesis of the split on the first component takes the second as a parameter, read off the
-- call's tuple where it stands
abbrev shunt : ℕ × ℕ → ℕ
shunt (zero , n)  = n
shunt (suc m , n) = shunt (m , suc n)

-- both components matched: the second is split beneath the first (leftmost place first)
abbrev both : Bool × Bool → ℕ
both (true , true)   = suc (suc (suc zero))
both (true , false)  = suc (suc zero)
both (false , true)  = suc zero
both (false , false) = zero

-- a constructor in a NESTED tuple, beside names and `_`; and a tuple inside a constructor inside a
-- tuple (the list's head is a pair)
infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  []  : List A
  ◌∷◌ : A → List A → List A

abbrev deep : ℕ × (Bool × ℕ) → ℕ
deep (a , (true , c))  = a + c
deep (_ , (false , c)) = c

abbrev heads : List (ℕ × ℕ) × ℕ → ℕ
heads ([] , k)           = k
heads ((a , _) ∷ _ , k) = a + k

-- a later argument is the one matched, the pair only taken apart (every clause writes it, so on
-- the spot, above the match): the hypothesis takes the two components and the call's tuple
-- supplies them one by one
abbrev swapSum : ℕ × ℕ → ℕ → ℕ
swapSum (a , b) zero    = a
swapSum (a , b) (suc k) = swapSum (b , a) k

-- an entry whose TYPE depends on the pair is restated over the components with it (`q : P p`
-- becomes `q : P (true , b)`, i.e. `q : ℕ`, inside the first clause)
abbrev «use» : (p : Bool × Bool) → P p → ℕ
«use» (true , _)  q = q
«use» (false , _) q = zero

-- inside an `elim` case's constructor pattern (the cases are compiled by the same code): the
-- list's head is a pair whose first component is matched, beside the tail's named hypothesis
abbrev evens : List (Bool × ℕ) → ℕ
evens = elim [ [] ↦ zero | ((true , n) ∷ (_ → r)) ↦ n + r | ((false , _) ∷ (_ → r)) ↦ r ]

-- recursion through one component while the OTHER, generalized, is matched further down: the
-- hypothesis takes the sibling as a parameter whatever the split below made of it (the
-- target shape must keep generalized components unrefined)
abbrev walk : ℕ × List ℕ → ℕ
walk (zero , xs)      = zero
walk (suc m , [])     = suc zero
walk (suc m , x ∷ xs) = x + walk (m , xs)

-- … and a dependent Σ: the vector's length IS the first component, its cases index equations
data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev vsum : (n : ℕ) × Vec ℕ n → ℕ
vsum (zero , nil)        = zero
vsum (suc m , cons x xs) = x + vsum (m , xs)

-- a later argument indexed by a PROJECTION of the pair: the pair is taken apart before that
-- argument is matched (placement, matches §8.1 as built), so `p.0` is a variable the match solves
-- rather than a term its index equation stays stuck on
abbrev atIndex : (p : ℕ × ℕ) → Vec ℕ p.0 → ℕ
atIndex (n , m) nil         = m
atIndex (n , m) (cons x xs) = x + m

-- nested structural recursion through both components — Ackermann on a pair, exactly as its
-- curried self: the inner call is the second component's hypothesis, the outer the first's with
-- the second component varied
abbrev ack : ℕ × ℕ → ℕ
ack (zero , n)      = suc n
ack (suc m , zero)  = ack (m , suc zero)
ack (suc m , suc n) = ack (m , ack (suc m , n))

-- a tuple whose type is a `×` only AFTER an earlier argument is matched (`U b`) waits for that
-- match, as a named pair would; an index family over the pair solves the constructor's field to
-- the tuple of components, and a second tuple pattern at that field names them again
abbrev U : Bool → Type 0
U true  = ℕ × ℕ
U false = Bool × ℕ

abbrev later : (b : Bool) → U b → ℕ
later true  (x , y) = x + y
later false (c , y) = y

data W : ℕ × ℕ → Type 0 where
  mk : (q : ℕ × ℕ) → W q

abbrev wIdx : (p : ℕ × ℕ) → W p → ℕ
wIdx (a , b) (mk (c , d)) = a + d

-- a family indexed by a pair VALUE, matched beside tuple patterns for its indices (the standard
-- library's `Pointwise` over products): the pairs standing whole as that argument's indices wait
-- for its match, which instantiates them to the constructor's target tuples; the tuple patterns
-- then move onto those component-wise (names onto the fields, a constructor checked against a
-- determined constructor — `onlyT`'s `true` — and `_` where a compound term was determined)
data PW : ℕ × ℕ → ℕ × ℕ → Type 0 where
  pw : (a b c d : ℕ) → Id ℕ a c → Id ℕ b d → PW (a , b) (c , d)

abbrev sum4 : (p q : ℕ × ℕ) → PW p q → ℕ
sum4 (a , b) (c , d) (pw _ _ _ _ r s) = a + b + c + d

data D2 : Bool × ℕ → Type 0 where
  dt : (n : ℕ) → D2 (true , n)
  df : D2 (false , zero)

abbrev onlyT : (p : Bool × ℕ) → D2 p → ℕ
onlyT (true , n)  (dt m) = m + n
onlyT (false , _) df     = zero

-- a tuple pattern at a position an indexed match determines to be the constructor's own field
-- moves onto that field; a NAME for the field beside it denotes the pair — the record of the
-- components (`named`: `m` is `(a , b)` there)
data D : ℕ × ℕ → Type 0 where
  d1 : (m : ℕ × ℕ) → D m
  d2 : (k : ℕ × ℕ) → Bool → D k

abbrev named : (n : ℕ × ℕ) → D n → ℕ
named (a , b) (d1 m) = a + m.1
named n (d2 k x)     = n.1

-- the components stand where the pair stood: the call varies the second component and the later
-- argument together, here exchanging them
abbrev hd : ℕ × ℕ → ℕ → ℕ
hd (zero , b) k          = b
hd (suc m , b) k         = hd (m , k) b

-- dep (true,false) = 1; shunt (2,3) = 5; both (true,false) = 2; deep (1,(true,2)) = 3;
-- heads ((4,0) ∷ [], 1) = 5; swapSum (1,2) 3 = 2; use (true,true) 7 = 7;
-- evens [(true,2),(false,9),(true,1)] = 3; walk (2 , [3,1]) = 4; vsum (2 , [1,2]) = 3;
-- atIndex (1 , 2) [3] = 5; ack (1 , 2) = 4; hd (1 , 5) 7 = hd (0 , 7) 5 = 7;
-- later true (1 , 2) = 3; wIdx (4 , 0) (mk (4 , 0)) = 4;
-- sum4 (1 , 2) (1 , 2) (pw …) = 6; onlyT (true , 2) (dt 2) = 4; named (2 , 3) (d1 (2 , 3)) = 5   →  73
abbrev total : ℕ
total = dep (true , false)
      + shunt (suc (suc zero) , suc (suc (suc zero)))
      + both (true , false)
      + deep (suc zero , (true , suc (suc zero)))
      + heads ((suc (suc (suc (suc zero))) , zero) ∷ [] , suc zero)
      + swapSum (suc zero , suc (suc zero)) (suc (suc (suc zero)))
      + «use» (true , true) (suc (suc (suc (suc (suc (suc (suc zero)))))))
      + evens ((true , suc (suc zero)) ∷ (false , suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) ∷ (true , suc zero) ∷ [])
      + walk (suc (suc zero) , suc (suc (suc zero)) ∷ suc zero ∷ [])
      + vsum (suc (suc zero) , cons (suc zero) (cons (suc (suc zero)) nil))
      + atIndex (suc zero , suc (suc zero)) (cons (suc (suc (suc zero))) nil)
      + ack (suc zero , suc (suc zero))
      + hd (suc zero , suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc (suc (suc (suc zero)))))))
      + later true (suc zero , suc (suc zero))
      + wIdx (suc (suc (suc (suc zero))) , zero) (mk (suc (suc (suc (suc zero))) , zero))
      + sum4 (suc zero , suc (suc zero)) (suc zero , suc (suc zero)) (pw (suc zero) (suc (suc zero)) (suc zero) (suc (suc zero)) refl refl)
      + onlyT (true , suc (suc zero)) (dt (suc (suc zero)))
      + named (suc (suc zero) , suc (suc (suc zero))) (d1 (suc (suc zero) , suc (suc (suc zero))))
