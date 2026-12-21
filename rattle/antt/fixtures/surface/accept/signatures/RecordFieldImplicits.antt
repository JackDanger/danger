-- expect: accept
-- nf: test
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A record FIELD's type may open with implicit binders (docs/elaborator/s4 §4.11 "where implicit
-- binders may occur" lists a field's type among the declared telescopes). The field's implicits are
-- decided determined at the declaration with the record's parameters and earlier fields given
-- (`Hom`, an earlier field, heads the type `X` and `Y` are read from, as a parameter's
-- projection `𝒞.Hom` does in `Func`); a later field's type uses an earlier field with its
-- implicits inserted (`idl : … comp id f ≡ f`); a projection `𝒞.comp f g` inserts and solves
-- them as a definition's are; the projection FUNCTION `Cat.comp 𝒞 f g` likewise past its record
-- argument; a record literal's field value has them inserted (`comp = λ f g. …`) or names them
-- (`comp = λ {X} {Y} {Z} f g. …`); and a field implicit determined only by the field's RESULT type
-- is inserted where the projection is checked against a type (`𝒞.id` at `Hom x x`) and may be
-- given by name (`Cat.id 𝒞 {X = x}`, `𝒞.id {X = x}`). mathlib's `F.map f` — the objects read off `f : X ⟶ Y` — is
-- the motivating shape (`fmap`).
abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = PathP (λ _. A) a b

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ i. a

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

pub record Cat {ℓ} (Ob : Type ℓ) : Type (ℓ + 1) where
  pub Hom  : Ob → Ob → Type ℓ
  pub id   : {X : Ob} → Hom X X                                   -- determined by the RESULT only
  pub comp : {X Y Z : Ob} → Hom X Y → Hom Y Z → Hom X Z           -- determined by the later arguments
  pub idl  : {X Y : Ob} (f : Hom X Y) → comp id f ≡ f             -- earlier fields used with their implicits inserted

-- an OPERATOR-named field with implicits, used infix and as a section in the later laws (the
-- 1lab / agda-categories spelling)
pub record Cat' {ℓ} (Ob : Type ℓ) : Type (ℓ + 1) where
  pub Hm    : Ob → Ob → Type ℓ
  infixr 9 ◌∘◌
  pub ◌∘◌   : {X Y Z : Ob} → Hm Y Z → Hm X Y → Hm X Z
  pub assoc : {W X Y Z : Ob} (f : Hm W X) (g : Hm X Y) (h : Hm Y Z) → (h ∘ g) ∘ f ≡ h ∘ (g ∘ f)
  pub secl  : {X Y Z : Ob} (f : Hm X Y) (g : Hm Y Z) → (◌∘ f) g ≡ g ∘ f

pub record Func {ℓ} {C D : Type ℓ} (𝒞 : Cat C) (𝒟 : Cat D) : Type (ℓ + 1) where
  pub obj    : C → D
  pub map    : {X Y : C} → 𝒞.Hom X Y → 𝒟.Hom (obj X) (obj Y)   -- under a PARAMETER's projection
  pub map-id : {X : C} → map (𝒞.id {X = X}) ≡ 𝒟.id

-- the codiscrete "category" on ℕ whose every hom-type is ℕ: the literal's field values with the
-- implicits inserted (`id`, `idl`) and named (`comp`); `zero + f` computes to `f`, so `idl` is `refl`
abbrev ℕCat : Cat ℕ
ℕCat = record { Hom = λ _ _. ℕ ; id = zero ; comp = λ {X} {Y} {Z} f g. f + g ; idl = λ f. refl }

-- projections with their implicits inserted: `.comp f g`, `.id` checked against a hom type, and
-- the projection function past its record argument, its implicit inserted or given by name
abbrev twice : {C : Type 0} (𝒞 : Cat C) {x : C} → 𝒞.Hom x x → 𝒞.Hom x x
twice 𝒞 f = 𝒞.comp f f

abbrev unit : {C : Type 0} (𝒞 : Cat C) (x : C) → 𝒞.Hom x x
unit 𝒞 x = 𝒞.id

abbrev unit' : {C : Type 0} (𝒞 : Cat C) (x : C) → 𝒞.Hom x x
unit' 𝒞 x = Cat.id 𝒞 {X = x}

abbrev unit'' : {C : Type 0} (𝒞 : Cat C) (x : C) → 𝒞.Hom x x
unit'' 𝒞 x = Cat.comp 𝒞 (unit 𝒞 x) (𝒞.id {X = x})

-- a functor's map at implicit objects, mathlib's `F.map f` (the categories explicit)
abbrev Id : {C : Type 0} (𝒞 : Cat C) → Func 𝒞 𝒞
Id 𝒞 = record { obj = λ X. X ; map = λ f. f ; map-id = refl }

abbrev fmap : {C D : Type 0} (𝒞 : Cat C) (𝒟 : Cat D) (F : Func 𝒞 𝒟) {X Y : C} → 𝒞.Hom X Y → 𝒟.Hom (F.obj X) (F.obj Y)
fmap 𝒞 𝒟 F f = F.map f

abbrev test : ℕ
-- (at the CONCRETE ℕCat, whose hom-types forget their objects, no object is read off a morphism:
-- given by name)
test = fmap ℕCat ℕCat (Id ℕCat) {X = zero} {Y = zero} (twice ℕCat {x = zero} (unit'' ℕCat zero))
