-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A V type's A is CHECKED against B's universe under r = 0 (docs/elaborator s4 §4.8, copying the
-- kernel's premise, docs/kernel/universe.md's `r=0 ⊢ A : Type ℓ    B : Type ℓ`), so its level is
-- compared by unification, which reads a level metavariable through its solution.
-- Here the levels of A, of B, or of both come from `ua`'s implicit level argument: a level
-- metavariable solved to the literal (or to the declaration's own ℓ) by the time the V type is
-- formed. In each definition below, under k = 0 (where `V 0 X Y e` is X, so `ua e k` is A and
-- `ua e' k` is B) the V type's A is `e`'s left type and lives in its B's universe, so each is well
-- formed by the rule that admits `direct` and must be admitted as `direct` is. (Guards against
-- a refusal of `viaUa` with "the A of a V type must be a type at the B's level,
-- `Type 0`, but it is in `Type 0`".)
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

-- A, B, e all written: accepted before and after
abbrev direct : (A B : Type 0) (e : Eqv A B) → 𝕀 → Type 0
direct A B e k = V k A B e

-- A's level is ua's solved level metavariable; under k = 0, `ua e k` is A
abbrev viaUa : (A B : Type 0) (e : Eqv A B) → 𝕀 → Type 0
viaUa A B e k = V k (ua e k) B e

-- the same with the level given: accepted before and after
abbrev viaUaExplicit : (A B : Type 0) (e : Eqv A B) → 𝕀 → Type 0
viaUaExplicit A B e k = V k (ua {0} e k) B e

-- B's level is the solved metavariable, A's the literal; under k = 0, `ua e' k` is B
abbrev mirror : (A B C : Type 0) (e : Eqv A B) (e' : Eqv B C) → 𝕀 → Type 0
mirror A B C e e' k = V k A (ua e' k) e

-- both levels are solved metavariables, two distinct ones
abbrev both : (A B C : Type 0) (e : Eqv A B) (e' : Eqv B C) → 𝕀 → Type 0
both A B C e e' k = V k (ua e k) (ua e' k) e

-- at the declaration's own level: the metavariable is solved to the parameter ℓ, not a literal
abbrev poly {ℓ} : (A B : Type ℓ) (e : Eqv A B) → 𝕀 → Type ℓ
poly A B e k = V k (ua e k) B e

-- A itself a V type written out, and A a definition unfolding to one: accepted before and after
abbrev nested : (A B : Type 0) (e : Eqv A B) → 𝕀 → Type 0
nested A B e k = V k (V k A B e) B e

abbrev viaDefinition : (A B : Type 0) (e : Eqv A B) → 𝕀 → Type 0
viaDefinition A B e k = V k (direct A B e k) B e

-- A left to the elaborator: determined by e's type (`Eqv A B` against `Equiv {0} _ B`), at a
-- dimension variable as at `0` (under r = 0 either way, A need only be some type in `Type 0`
-- until e's type determines it)
abbrev viaPlaceholder : (A B : Type 0) (e : Eqv A B) → 𝕀 → Type 0
viaPlaceholder A B e k = V k _ B e

abbrev viaPlaceholderAt0 : (A B : Type 0) (e : Eqv A B) → Type 0
viaPlaceholderAt0 A B e = V 0 _ B e
