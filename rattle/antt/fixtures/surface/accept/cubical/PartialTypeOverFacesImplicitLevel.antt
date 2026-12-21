-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The codomain of a partial type over a disjunction, `[k = 0 ∨ k = 1] → T`, is a TYPE under a
-- cofibration with two branches: it is elaborated once under each face, and one face's term is kept
-- if it serves in every face — is a type there, of the same sort, converting to that face's own
-- term (docs/elaborator s4, the context paragraph's "As built").
-- When T takes an implicit argument, each face's elaboration introduces its own
-- metavariables for it — for an implicit LEVEL, its own level metavariable, each solved to the
-- same level — so the sorts compared across the faces must be read through those solutions (the
-- kernel's sort of the term it will see), or two spellings of `Type 0` look different. Each
-- definition below has such a codomain: `Id a` with its level and type implicit (at level 0 and at
-- the declaration's ℓ), and the V line `ua e k`, whose faces really differ as values (A at k = 0,
-- B at k = 1) but are one term.
-- (Guards against a refusal with "this type
-- comes out differently under the different faces … (`Id {0} A a → A` versus `Id {0} A a → A`)".)
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib {ℓ} : (A B : Type ℓ) (f : A → B) (b : B) → Type ℓ
Fib A B f b = (a : A) × Path B (f a) b

abbrev Contr {ℓ} : (C : Type ℓ) → Type ℓ
Contr C = (c : C) × ((x : C) → Path C x c)

abbrev Eqv {ℓ} : (A B : Type ℓ) → Type ℓ
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

-- the line of types univalence needs; its level and end types are implicit, as in lib/Univalence
abbrev ua {ℓ} : {A B : Type ℓ} → Eqv A B → 𝕀 → Type ℓ
ua {A = A} {B = B} e i = V i A B e


abbrev Id {ℓ} : {X : Type ℓ} → X → Type ℓ
Id {X = X} x = X

abbrev constOverFaces : (A : Type 0) (a : A) (k : 𝕀) → [ k = 0 ∨ k = 1 ] → Id a → A
constOverFaces A a k = [ k = 0 ↦ λ v. v | k = 1 ↦ λ v. v ]

-- under k = 0 the V line is A and `e.0` takes it to B; under k = 1 it is B already
abbrev unglueEnds : (A B : Type 0) (e : Eqv A B) (k : 𝕀) → [ k = 0 ∨ k = 1 ] → ua e k → B
unglueEnds A B e k = [ k = 0 ↦ λ v. e.0 v | k = 1 ↦ λ v. v ]

-- at the declaration's own level, the metavariables are solved to the parameter ℓ
abbrev constOverFacesPoly {ℓ} : (A : Type ℓ) (a : A) (k : 𝕀) → [ k = 0 ∨ k = 1 ] → Id a → A
constOverFacesPoly A a k = [ k = 0 ↦ λ v. v | k = 1 ↦ λ v. v ]
