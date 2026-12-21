-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- antt's built-in module `Prim.Axiom`: the classical
-- principles. `Lem`, `Ac` and `PropResizing` are their statements. `lem` and `ac` are axioms: a
-- check lists them where something rests on them, and refuses them unless the project accepts them.
-- `resize` is proved from `lem`. The module is in every session and is not open: write
-- `from Prim.Axiom use lem`. Each principle holds at every level, and a use picks the level.
--
-- The forms matter, because univalence holds here. Excluded middle for all types is false (HoTT Book
-- Corollary 3.2.7), and so is choice over a type that is not a set (Lemma 3.8.5). A closed term that
-- rests on `lem` or `ac` may not compute to a value.

-- Excluded middle for mere propositions (HoTT Book (3.4.1), with Dec P for the Book's P + ¬P):
-- every mere proposition at level ℓ is decided.
abbrev pub Lem {ℓ} : Type (ℓ + 1)
Lem = (P : Type ℓ) → IsProp P → Dec P

axiom pub lem {ℓ} : Lem {ℓ}

-- Choice for a set-indexed family of sets (HoTT Book (3.8.3): if each Y x is merely inhabited
-- then the family merely has a section; equivalent to the Book's (3.8.1) with a family of mere
-- relations by its Lemma 3.8.2, and the shorter to assume). It implies LEM (Theorem 10.1.14; not
-- proved here). `lem` is an axiom all the same, so that what uses it alone does not list `ac`.
abbrev pub Ac {ℓ ℓ'} : Type ((ℓ ⊔ ℓ') + 1)
Ac = (X : Type ℓ) → IsSet X → (Y : X → Type ℓ') → ((x : X) → IsSet (Y x))
    → ((x : X) → ∥ Y x ∥₁) → ∥ ((x : X) → Y x) ∥₁

axiom pub ac {ℓ ℓ'} : Ac {ℓ, ℓ'}

-- Propositional resizing from level ℓ to level ℓ' (HoTT Book Axiom 3.5.5): every mere proposition P
-- at level ℓ has a logically equivalent mere proposition Q at level ℓ'. The Book states it as: the
-- inclusion Prop_{U_i} → Prop_{U_{i+1}} is an equivalence. Under univalence that inclusion (a
-- `Lift` record, as `std.Logic` has) is an embedding, so this is the same as
-- every P having a Q with `Lift Q ≡ P`, i.e. (its Lemma 3.3.3) with maps both ways — the two below;
-- and the Σ below is then itself a mere proposition, so assuming PropResizing, like LEM and AC,
-- adds no structure. At ℓ' = 0 it says every proposition is small: an impredicative encoding (a
-- quantification over all propositions of a level, which lands one level up) can be brought back
-- down with it.
abbrev pub PropResizing {ℓ ℓ'} : Type ((ℓ ⊔ ℓ') + 1)
PropResizing = (P : Type ℓ) → IsProp P → (Q : Type ℓ') × IsProp Q × (P → Q) × (Q → P)

-- LEM ⇒ resizing (a theorem, not an axiom; HoTT Book Exercise 3.10): a decided proposition is
-- logically equivalent to the unit type or to the empty type, and both exist at every level —
-- `Unit {ℓ'}`, and for the empty proposition at level ℓ' the functions `Unit {ℓ'} → ⊥` (the
-- prelude's ⊥ itself is at level 0). Excluded middle is used at the SOURCE level only.
-- (Unit is the record with no fields, so any two of its elements are judgmentally equal)
abbrev Unit-is_prop {ℓ} : IsProp (Unit {ℓ})
Unit-is_prop _ _ = λ _. tt

abbrev Empty {ℓ} : Type ℓ
Empty = Unit {ℓ} → ⊥

abbrev Empty-is_prop {ℓ} : IsProp (Empty {ℓ})
Empty-is_prop f g = absurd (f tt)

abbrev pub Lem→PropResizing {ℓ ℓ'} : Lem {ℓ} → PropResizing {ℓ, ℓ'}
Lem→PropResizing decide P h = by_cases (decide P h)
  where
    by_cases : Dec P → (Q : Type ℓ') × IsProp Q × (P → Q) × (Q → P)
    by_cases (yes p) = (Unit {ℓ'}, Unit-is_prop, λ _. tt, λ _. p)
    by_cases (no n) = (Empty {ℓ'}, Empty-is_prop, λ p. absurd (n p), λ e. absurd (e tt))

pub resize {ℓ ℓ'} : PropResizing {ℓ, ℓ'}
resize = Lem→PropResizing lem
