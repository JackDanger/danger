-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A parameterized mutual family with constructors INTERLEAVED across sorts (docs/kernel/eliminators.md:
-- one method per constructor in declaration order, shared by the eliminators of both sorts; ι picks
-- the method by the constructor's position), plus coe/hcom at each sort of the pair
-- (docs/kernel/kan-data.md: fields coerced along their declared types, recursive fields through the
-- sort they target). `exIsFalse` pins which methods ι picked (a different method choice changes the value), and
-- `coeTIs` pins the coercion's result against the hand-written constructor form.
data Bool : Type 0 where
  true : Bool
  false : Bool
data Forest | Tree (A : Type 0) : Type 0 where
  fnil  : Forest A
  node  : A → Forest A → Tree A
  fcons : Tree A → Forest A → Forest A
  leaf  : A → Tree A

not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b

-- parity of the number of leaves+nodes, by mutual elimination
sizeF : (A : Type 0) → Forest A → Bool
sizeF = λ A f. elim Forest {0} A (λ _. Bool) (λ _. Bool)
  true
  (λ a f fh. not fh)
  (λ t th f fh. elim Bool {0} (λ _. Bool) (not fh) fh th)
  (λ a. false)
  f

sizeT : (A : Type 0) → Tree A → Bool
sizeT = λ A t. elim Tree {0} A (λ _. Bool) (λ _. Bool)
  true
  (λ a f fh. not fh)
  (λ t th f fh. elim Bool {0} (λ _. Bool) (not fh) fh th)
  (λ a. false)
  t

ex : (A : Type 0) (a : A) → Bool
ex = λ A a. sizeT A (node a (fcons (leaf a) (fcons (node a fnil) fnil)))

coeT : (A : 𝕀 → Type 0) (a : A 0) (f : Forest (A 0)) → Tree (A 1)
coeT = λ A a f. coe 0 1 (z. Tree (A z)) (node a (fcons (leaf a) f))

hF : (A : Type 0) (t : Tree A) (f : Forest A) → 𝕀 → Forest A
hF = λ A t f (i : 𝕀). hcom 0 1 (Forest A) [ i = 0 ↦ j. fcons t f | i = 1 ↦ j. fcons t f ] (fcons t f)

Eq : Bool → Bool → Type 1
Eq = λ x y. (Q : Bool → Type 0) → Q x → Q y

-- node, fcons(leaf), fcons(node fnil), fnil: not (parity …) worked out by hand is false
exIsFalse : (A : Type 0) (a : A) → Eq (ex A a) false
exIsFalse = λ A a Q q. q

EqT : (T : Type 0) → T → T → Type 1
EqT = λ T x y. (Q : T → Type 0) → Q x → Q y

coeTIs : (A : 𝕀 → Type 0) (a : A 0) (f : Forest (A 0)) → EqT (Tree (A 1)) (coeT A a f) (node (coe 0 1 (z. A z) a) (fcons (leaf (coe 0 1 (z. A z) a)) (coe 0 1 (z. Forest (A z)) f)))
coeTIs = λ A a f Q q. q
