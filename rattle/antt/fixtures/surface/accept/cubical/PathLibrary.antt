-- expect: accept
-- nf: moved
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §1.6 in the explicit language (every level and type argument written,
-- no unifier yet): the extension type with two endpoint faces is the kernel's path type; λ into
-- it, path application, hcom and coe elaborate to the kernel's forms (docs/elaborator s4 §4.3,
-- §4.4, §4.8) and compute there — sym of refl at Bool is refl by computation of hcom at a data
-- type, coe along a constant line is the identity.
data Bool : Type 0 where
  true false : Bool

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : (A : Type ℓ) (a : A) → Path {ℓ} A a a
refl A a = λ i. a

abbrev ap {ℓ} : (A B : Type ℓ) (f : A → B) (x y : A) → Path {ℓ} A x y → Path {ℓ} B (f x) (f y)
ap A B f x y p = λ i. f (p i)

abbrev funext {ℓ} : (A B : Type ℓ) (f g : A → B) → ((x : A) → Path {ℓ} B (f x) (g x)) → Path {ℓ} (A → B) f g
funext A B f g h = λ i x. h x i

abbrev sym {ℓ} : (A : Type ℓ) (a b : A) → Path {ℓ} A a b → Path {ℓ} A b a
sym A a b p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev trans {ℓ} : (A : Type ℓ) (a b c : A) → Path {ℓ} A a b → Path {ℓ} A b c → Path {ℓ} A a c
trans A a b c p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]

abbrev transport {ℓ} : (A B : Type ℓ) → Path {ℓ + 1} (Type ℓ) A B → A → B
transport A B p a = coe 0 1 (i. p i) a

abbrev sym-refl : Path {0} (Path {0} Bool true true) (sym {0} Bool true true (refl {0} Bool true)) (refl {0} Bool true)
sym-refl = refl {0} (Path {0} Bool true true) (refl {0} Bool true)

abbrev moved : Bool
moved = transport {0} Bool Bool (refl {1} (Type 0) Bool) false
