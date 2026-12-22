-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Course-of-values recursion (matches §11.7) where the memo node is NOT the definition's root, sits
-- ABOVE another split, and where the descendant is reached through an INFINITARY field:
-- `sel` splits its Bool first and recurses two deep on its second argument (the memo is bound in
-- the `true` case's split); `both` recurses two deep on its first and splits its second beneath
-- the memo node; `depth (os (olim g))`
-- calls `depth (g zero)` — the memo's component for an infinitary field is a function, applied
-- to the call's argument. Further down: constructors with two and with interleaved recursive
-- fields (the memo's component order), two memo arguments on one path, outer hypotheses and
-- memos read by the confirmation at every binding, and the rule that a call served by something bound
-- above — a hypothesis one constructor down at an argument matched earlier (`fk`, `gw`, `fb`),
-- or a memo at an earlier argument it is also deep at (`p4`) — asks for no memo, while a
-- hypothesis matched later, or for another node or component of the argument, does not count
-- (`fk2`, `g2`, `g5`, `g6`). A companion of
-- CourseOfValues.antt.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

-- non-root memo: column 1 split plainly first, deep recursion on column 2
abbrev sel : Bool → ℕ → ℕ
sel true zero = zero
sel true (suc zero) = zero
sel true (suc (suc n)) = suc (sel true n)
sel false n = n

-- a memo node ABOVE another split: deep recursion on column 1, then a split on column 2 beneath
abbrev both : ℕ → Bool → ℕ
both zero b = zero
both (suc zero) b = zero
both (suc (suc n)) true = suc (both n true)
both (suc (suc n)) false = both n false

-- infinitary: a descendant through a function field
data Ord : Type 0 where
  oz : Ord
  os : Ord → Ord
  olim : (ℕ → Ord) → Ord

abbrev depth : Ord → ℕ
depth oz = zero
depth (os oz) = suc zero
depth (os (os o)) = suc (suc (depth o))
depth (os (olim g)) = suc (depth (g zero))
depth (olim g) = depth (g (suc zero))

-- the only deep call an APPLICATION of an infinitary field (the pre-scan reads its head)
abbrev lim2 : Ord → ℕ
lim2 oz = zero
lim2 (olim g) = zero
lim2 (os oz) = zero
lim2 (os (olim g)) = suc (lim2 (g zero))
lim2 (os (os o)) = suc zero

-- two recursive fields: the memo's components are per recursive field IN ORDER (`.0`/`.1` the
-- left subtree's, `.2`/`.3` the right's), so left- and right-descending calls must not be
-- confused — `lmost` and `rmost` differ on an asymmetric tree
data T : Type 0 where
  lf : ℕ → T
  nd : T → T → T

abbrev lmost : T → ℕ
lmost (lf k) = k
lmost (nd (lf k) r) = k
lmost (nd (nd a b) r) = lmost a

abbrev rmost : T → ℕ
rmost (lf k) = k
rmost (nd l (lf k)) = k
rmost (nd l (nd a b)) = rmost b

-- two memo columns on one path: the second argument's memo node sits inside the first's step
-- function, whose memo it mentions (matches §13 reads the outer memo first)
abbrev dd : ℕ → ℕ → ℕ
dd zero m = m
dd (suc zero) m = m
dd (suc (suc n)) zero = n
dd (suc (suc n)) (suc zero) = n
dd (suc (suc n)) (suc (suc m)) = suc (dd n (dd (suc (suc n)) m))

-- recursive fields INTERLEAVED with non-recursive ones: the memo's components count the
-- recursive fields only (l ↦ .0/.1, r ↦ .2/.3 although r is the third field)
data T4 : Type 0 where
  lf4 : ℕ → T4
  nd4 : T4 → ℕ → T4 → ℕ → T4

abbrev cross : T4 → ℕ
cross (lf4 k) = k
cross (nd4 (lf4 k) a r b) = k
cross (nd4 (nd4 ll a2 lr b2) a (lf4 k) b) = k
cross (nd4 (nd4 ll a2 lr b2) a (nd4 rl a3 rr b3) b) = cross lr
-- the memo node's cases call the function ONE deep through an OUTER argument's hypothesis
-- (`gk k zero`), and a deeper clause uses the memo without mentioning that hypothesis: matches §13
-- reads the hypothesis anyway (the recorded step function relies on it)
abbrev gk : ℕ → ℕ → ℕ
gk zero m = m
gk (suc k) zero = k
gk (suc k) (suc zero) = gk k zero
gk (suc k) (suc (suc m)) = suc (gk (suc k) m)

-- two memos where the OUTER one is re-bound beneath the inner one's node (the last split is on
-- the first argument's descendant): every binding of a memo reads as its reading
abbrev ee : ℕ → ℕ → ℕ
ee zero m = zero
ee (suc zero) m = zero
ee (suc (suc n)) zero = zero
ee (suc (suc n)) (suc zero) = zero
ee (suc (suc zero)) (suc (suc m)) = ee zero m
ee (suc (suc (suc k))) (suc (suc m)) = suc (ee (suc k) (ee (suc (suc (suc k))) m))

abbrev six : ℕ
six = suc (suc (suc (suc (suc (suc zero)))))

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev t4 : T4
t4 = nd4 (nd4 (lf4 (suc zero)) zero (lf4 (suc (suc zero))) zero) zero (nd4 (lf4 (suc (suc (suc zero)))) zero (lf4 six) (suc zero)) zero

abbrev asym : T
asym = nd (nd (lf (suc zero)) (lf (suc (suc zero)))) (nd (lf (suc (suc (suc zero)))) (lf six))

-- a call ONE deep at the first argument that passes a two-deep piece of the second asks for no
-- memo (it is the first argument's hypothesis), and a
-- sibling clause's call one deep at the second argument is that argument's own hypothesis
abbrev fk : ℕ → List ℕ → Bool → ℕ
fk zero l b = zero
fk (suc k) [] b = zero
fk (suc k) (x ∷ xs) true = fk (suc k) xs false
fk (suc k) (x ∷ []) false = zero
fk (suc k) (x ∷ y ∷ ys) false = suc (fk k ys false)


-- the ONE-deep argument is matched BELOW the deep one: its hypothesis keeps the list refined and
-- cannot serve, so the memo is kept and serves the call with that argument varied (the converse
-- of `fk`)
abbrev fk2 : ℕ → List ℕ → Bool → ℕ
fk2 n [] b = zero
fk2 n (x ∷ []) b = zero
fk2 zero (x ∷ y ∷ ys) b = zero
fk2 (suc k) (x ∷ y ∷ ys) b = suc (fk2 k ys b)

-- deep at the first argument, one deep at the second matched beneath it: the memo serves
abbrev g2 : ℕ → ℕ → ℕ
g2 zero k = k
g2 (suc zero) k = k
g2 (suc (suc n)) zero = n
g2 (suc (suc n)) (suc k) = g2 n k

-- a call one deep at an INNER node under a non-recursive field (`gw (w k) …` under
-- `w (suc k)`) is that node's hypothesis call: no memo at the third argument, whose own
-- hypothesis serves the second clause's call
data W : Type 0 where
  w : ℕ → W

abbrev gw : W → Bool → ℕ → ℕ
gw (w zero) b n = zero
gw (w (suc k)) true (suc j) = suc (gw (w (suc k)) true j)
gw (w (suc k)) true zero = zero
gw (w (suc k)) false zero = zero
gw (w (suc k)) false (suc zero) = zero
gw (w (suc k)) false (suc (suc m)) = gw (w k) false m

-- one deep at a tuple COMPONENT (argument 1, matched first) while passing a two-deep piece of
-- the list: the component's hypothesis serves, no memo at the list
abbrev fb : ℕ × Bool → List ℕ → ℕ
fb (zero , b) l = zero
fb (suc k , b) [] = zero
fb (suc k , b) (x ∷ []) = zero
fb (suc k , b) (x ∷ y ∷ ys) = suc (fb (k , b) ys)

-- deep at BOTH arguments: the first argument's memo (bound above) serves the call with the
-- second argument among its members, so the second argument's match binds no memo and its
-- sibling clause's call one deep there is that match's own hypothesis
abbrev p4 : ℕ → ℕ → Bool → ℕ
p4 zero m b = m
p4 (suc zero) m b = m
p4 (suc (suc n)) zero b = n
p4 (suc (suc n)) (suc k) true = p4 (suc (suc n)) k true
p4 (suc (suc n)) (suc zero) false = zero
p4 (suc (suc n)) (suc (suc m)) false = p4 n m false

-- hypotheses LEFT BEHIND (dead) above the memo node, at a dependent type gone stale: matches §13 reads
-- every live callable hypothesis above a memo node, and must skip these
abbrev GT : T → Type 0
GT (lf k) = ℕ
GT (nd l r) = ℕ
abbrev FT : T → Type 0
FT (lf k) = ℕ
FT (nd l r) = GT r
abbrev pF : (t : T) → ℕ → FT t
pF (lf k) m = k
pF (nd (lf j) (lf i)) m = j
pF (nd (lf j) (nd c d)) m = j
pF (nd (nd a b) (lf i)) m = i
pF (nd (nd a b) (nd c d)) zero = zero
pF (nd (nd a b) (nd c d)) (suc zero) = zero
pF (nd (nd a b) (nd c d)) (suc (suc m)) = pF (nd (nd a b) (nd c d)) m

-- the one-deep spelling is for an INNER node of the first argument matched BELOW the memo node
-- (clause 2 leaves `r` a variable, so the second argument is matched before `r`): that node's
-- hypothesis is not above, the outer node's is — only a hypothesis for the very descendant the
-- call writes exempts, so the memo is bound and serves the call, the first argument compared as
-- kept
abbrev g5 : T → ℕ → ℕ
g5 (lf k) m = zero
g5 (nd a r) zero = suc zero
g5 (nd a (lf k)) (suc m) = zero
g5 (nd a (nd (lf k) d)) (suc m) = zero
g5 (nd a (nd (nd b c) d)) (suc zero) = zero
g5 (nd a (nd (nd b c) d)) (suc (suc n)) = g5 (nd a (nd (nd b c) d)) n

-- likewise with tuple components: component A's hypothesis is above the list's memo node,
-- component B is matched below it and is a generalized member there — the call one deep at B is
-- served by the memo with B supplied, A compared as kept at the memo node's shape
abbrev g6 : ℕ × ℕ → List ℕ → ℕ
g6 (zero , b) l = b
g6 (suc a , b) [] = a
g6 (suc a , zero) (x ∷ l) = x
g6 (suc a , suc b) (x ∷ []) = b
g6 (suc a , suc b) (x ∷ y ∷ ys) = g6 (suc a , b) ys

-- an OVERLOADED constructor name whose two constructors lay their fields out differently
-- (T1's `bin` has an implicit field first): the one-deep descendant's address is taken as the
-- pattern WRITES it (explicit sub-pattern #1), the same under either candidate, so `t`'s
-- hypothesis above exempts the list from a memo, and the list's own hypothesis serves the third clause's call
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
data T1 : Type 0 where
  tip : T1
  bin : {i : ℕ} → Vec Bool i → T1 → T1
data T2 : Type 0 where
  tip : T2
  bin : ℕ → T2 → T2
abbrev fo : T2 → List ℕ → Bool → ℕ
fo tip l b = zero
fo (bin k t) [] b = k
fo (bin k t) (x ∷ xs) true = fo (bin k t) xs false
fo (bin k t) (x ∷ []) false = k
fo (bin k t) (x ∷ y ∷ ys) false = suc (fo t ys false)

abbrev results : List ℕ
results = sel true six ∷ both six false ∷ depth (os (olim (λ k. os (os oz)))) ∷ lim2 (os (olim (λ k. os (os oz)))) ∷ lmost asym ∷ rmost asym ∷ dd six six ∷ cross t4 ∷ gk (suc (suc zero)) (suc (suc (suc (suc zero)))) ∷ ee (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc zero)))) ∷ fk six (zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ []) false ∷ fk six (zero ∷ zero ∷ zero ∷ []) true ∷ fk2 (suc (suc (suc zero))) (zero ∷ zero ∷ zero ∷ zero ∷ []) true ∷ g2 six (suc (suc zero)) ∷ gw (w six) false six ∷ gw (w six) true (suc six) ∷ fb (six , true) (zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ []) ∷ p4 six six false ∷ p4 six (suc (suc (suc zero))) true ∷ pF (nd (nd (lf six) (lf six)) (nd (lf six) (lf six))) six ∷ g5 (nd (lf zero) (nd (nd (lf zero) (lf zero)) (lf zero))) (suc (suc (suc (suc zero)))) ∷ g6 (suc (suc (suc zero)) , suc (suc (suc (suc (suc zero))))) (zero ∷ zero ∷ zero ∷ zero ∷ []) ∷ fo (bin zero (bin zero (bin (suc zero) tip))) (zero ∷ zero ∷ zero ∷ zero ∷ zero ∷ []) false ∷ []
