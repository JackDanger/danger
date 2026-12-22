-- expect: accept
-- nf: viaImplicit
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A record type with NO fields — Prim's `Unit {ℓ}`, or any declared `record R … where` with none — has exactly one
-- element up to η, `record {}` (named `tt` for `Unit`). So a metavariable of such a type is solved
-- outright, whatever position it stands in: the first time a comparison meets it at its type, and
-- otherwise at the end of the declaration (docs/elaborator/s5 §5.2, the η-split at zero fields);
-- it is never reported unsolved, and an implicit binder of such a type is determined even when
-- nothing mentions it (§4.11). "Hereditarily": a record all of whose fields are of such types is
-- one too. `tt` is a definition, not a constructor — nothing matches on it; a clause takes a
-- variable or `_` where Agda would write the pattern `tt`, and η does the rest.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

-- Prim's Unit at level 0, named once (a bare `Unit` leaves its level to be determined)
abbrev U : Type 0
U = Unit {0}

-- Prim's Unit: any two elements are the same, so IsProp needs no match
abbrev isPropUnit : IsProp U
isPropUnit x y = refl

abbrev isContrUnit : IsContr U
isContrUnit = (tt, λ u. refl)

-- what Agda proves by matching `tt` holds for a variable
abbrev toTt : (u : U) → u ≡ tt
toTt u = refl

abbrev constantOn : (P : U → Type 0) → P tt → (u : U) → P u
constantOn P p u = p

-- an implicit of type Unit that NOTHING mentions: determined, and solved at each use
abbrev pointed : {u : U} → ℕ → ℕ
pointed n = n

abbrev usePointed : ℕ
usePointed = pointed zero

-- an implicit met only under a binder the metavariable cannot depend on (not a pattern problem):
-- solved by η all the same (this was refused while Unit was a data type)
data AtTop : U → Type 0 where
  here : (v : U) → AtTop v

abbrev whole : {u : U} → ((v : U) → AtTop u) → ℕ
whole k = zero

abbrev viaImplicit : ℕ
viaImplicit = whole (λ v. here v)

-- hereditarily: a record of units is a unit
pub record Two : Type 0 where
  pub l : U
  pub r : U

abbrev both : {t : Two} → ℕ
both = zero

abbrev useBoth : ℕ
useBoth = both

abbrev twoProp : (s t : Two) → s ≡ t
twoProp s t = refl

-- a function INTO Unit is determined too: it is λ _. tt
abbrev family : {f : ℕ → U} → AtTop (f zero) → ℕ
family h = zero

abbrev useFamily : ℕ
useFamily = family (here tt)
