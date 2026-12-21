-- expect: accept
-- nf: at-bool
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §1.6 verbatim, "library definitions, not keywords": PathP and ◌≡◌ over
-- the extension type, refl, ap, fun-ext (f and g inferred from the pattern `f x` in h's type),
-- sym by composition and sym' by coercion, ◌∙◌, transport — one λ and one application for paths
-- as for functions (§2.4; docs/elaborator/s4 §4.3, §4.8). lib/src/Path.antt is the same
-- vocabulary as the library ships it; this file pins the page's text. `ua` and
-- `not_by_transport` of §1.6 need ◌≃◌ and are held back.
--   The pinned normal form, traced: `transport (λ _. Bool) true` is coe along a constant line at
-- a closed sort, the identity (docs/kernel/kan-data.md); `sym' refl` coerces along a line of PATH
-- types, which is com in the family with the boundary as tubes (docs/kernel/extension-types.md
-- §4), here an hcom at Bool with cap true and both tubes constantly true — and an hcom at a
-- plain sort whose cap and live tubes are headed by one constructor computes to it (kan-data.md
-- "Composition") — so λ j. true; `sym refl` is λ i. true the same way; and the composite's hcom
-- again has cap and tubes true: the constant path.
-- library definitions, not keywords:
abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = PathP (λ _. A) a b         -- an implicit given by name; a path constructor's  base ≡ base
                                             --   is literally (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ i. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev fun-ext {ℓ ℓ'} : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x} → ((x : A) → f x ≡ g x) → f ≡ g
fun-ext h = λ i x. h x i            -- f, g are inferable: they occur as  f x  (a pattern) in h's type

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]     -- by composition: cap a, faces p and a

abbrev sym' {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym' {a = a} p = coe 0 1 (i. p i ≡ a) refl                             -- by coercion of refl along i. (p i ≡ a)

infixr 30 ◌∙◌
abbrev ◌∙◌ {ℓ} : {A : Type ℓ} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
◌∙◌ {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]

abbrev transport {ℓ} : {A B : Type ℓ} → A ≡ B → A → B        -- this ≡ is at Type ℓ, so it lives in Type (ℓ + 1)
transport p a = coe 0 1 (i. p i) a

data Bool : Type 0 where
  true false : Bool

abbrev at-bool : true ≡ true
at-bool = sym refl ∙ sym' (refl {a = transport (λ _. Bool) true})
