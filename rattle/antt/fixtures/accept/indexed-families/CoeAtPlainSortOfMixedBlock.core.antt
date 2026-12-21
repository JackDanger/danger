-- expect: accept
-- nf: coeBranch
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Guards against a refusal ([NotYetSupported]). coe headed by the UNINDEXED
-- sort of a declaration whose other sort is indexed (the Tree | Forest of TreeForest.core.antt): the
-- declaration has indices, so coercion at each of its sorts is Cavallo–Harper's fcoe ∘ tcoe
-- (Fig. 8; docs/kernel/kan-data.md "Coercion"), and at Tree, whose index telescope is empty,
-- every fcoe steps to its argument, leaving total-space coercion — the constructor rebuilt with
-- its fields coerced along their declared types: the element along the parameter line, the length
-- along ℕ (a closed sort, where coe is the identity), the Forest field through the formal
-- coercions of ITS sort (tcoe's backward fcoe s⇝r along the constructor's own index line, inside
-- coe's outward fcoe r⇝s along the field type's index line; both lines are the constant numeral
-- here and neither fcoe reduces, kan-data.md "Why `fcoe` along a judgmentally constant index
-- line cannot reduce"). The parameter line is a neutral path in the universe, `L @ i`, so each
-- coerced element is a stuck `coe` along it, and on a neutral tree the whole coe is one stuck head
-- (coeTree), as at any sort without indices. MixedDeclarationCoe.core.antt is the same rule along a
-- type-variable line; the normal form pinned here goes one constructor deeper (an fcons holding a
-- subtree).
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Tree (A : Type 0) : Type 0 | Forest : ℕ → Type 0 where
  node  : A → (n : ℕ) → Forest A n → Tree A
  fnil  : Forest A zero
  fcons : (n : ℕ) → Tree A → Forest A n → Forest A (suc n)

coeTree : (L : Path (Type 0) ℕ ℕ) → Tree (L @ 0) → Tree (L @ 1)
coeTree = λ L t. coe 0 1 (i. Tree (L @ i)) t

coeLeaf : (L : Path (Type 0) ℕ ℕ) → ℕ → Tree (L @ 1)
coeLeaf = λ L a. coe 0 1 (i. Tree (L @ i)) (node a zero fnil)

coeBranch : (L : Path (Type 0) ℕ ℕ) → ℕ → ℕ → Tree (L @ 1)
coeBranch = λ L a b. coe 0 1 (i. Tree (L @ i)) (node a (suc zero) (fcons zero (node b zero fnil) fnil))
