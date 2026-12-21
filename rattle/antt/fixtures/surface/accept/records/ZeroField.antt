-- expect: accept
-- nf: viaCoe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A record with NO fields is a unit type with η (docs/kernel/core.md "records"). Conversion is type-directed and compares two elements of a
-- record type by their projections, so with none to compare any two elements are equal — two
-- distinct variables included —, the empty literal `record {}` inhabits it, a function out of it
-- is judgmentally constant, and `coe` / `hcom` at such a type compute, by the componentwise record
-- rule with no components, to `record {}` (η identifies that with the argument). The structural zero-field type is written `record {}` too
-- (RecordTypeWithNoName.antt beside this file); this file has the declared ones. An implicit argument of such a type is
-- always solved, by `record {}` (UnitImplicits.antt beside this file has the cases; Prim's `Unit`
-- is this kind of record).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = PathP (λ _. A) a b

record ⊤ : Type 0 where

record Top {ℓ} (A : Type ℓ) : Type ℓ where

abbrev pt : ⊤
pt = record {}

abbrev ptA : Top {0} ℕ
ptA = record {}

-- η: any two elements are the same element
abbrev eta : (u v : ⊤) → u ≡ v
eta u v = λ _. u

abbrev etaLit : (u : Top {0} ℕ) → u ≡ record {}
etaLit u = λ _. u

-- so a function out of it takes one value
abbrev constant : (f : ⊤ → ℕ) (u v : ⊤) → f u ≡ f v
constant f u v = λ _. f pt

-- and two paths in it are the same path
abbrev pathEta : (u v : ⊤) (p q : u ≡ v) → p ≡ q
pathEta u v p q = λ _. p

-- a zero-field record as a data index: the index is always `pt` up to η, so the family is
-- inhabited at every index by the one constructor
data AtTop : ⊤ → Type 0 where
  here : AtTop pt

abbrev everywhere : (u : ⊤) → AtTop u
everywhere u = here

-- coe along a line of zero-field types computes to the empty tuple (the argument, up to η)
abbrev viaCoe : ⊤
viaCoe = coe 0 1 (_. ⊤) pt

abbrev coeId : (u : ⊤) → coe 0 1 (_. ⊤) u ≡ u
coeId u = λ _. u

-- an implicit of a zero-field record type, determined by a whole occurrence (a data index) and
-- solved at the use
abbrev whole : {u : ⊤} → AtTop u → ℕ
whole h = zero

abbrev useWhole : ℕ
useWhole = whole here
