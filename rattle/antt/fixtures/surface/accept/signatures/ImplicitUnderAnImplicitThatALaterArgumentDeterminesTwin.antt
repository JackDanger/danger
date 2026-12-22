-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An implicit argument may stand under nothing but ANOTHER implicit argument, if the type of an EARLIER explicit argument determines
-- that other one (docs/elaborator/s4 §4.11). A use reads its arguments from left to right: in `map' F h` the type
-- of `F` gives `C` and `D`, so `C` is known when `h` meets `C.Hom X Y`, and `X` and `Y` are read off it. The same in
-- a `mod _` block's parameters, a constructor's fields, a record field's type and a type former's parameters; under an applied
-- family as under a projection (`fib`); and in the result type, where the implicit is determined by the result only (`idAt`).
-- Every use here is at variables, and leaves nothing unsolved. What the rule costs: reject/signatures/AKnownHeadThatForgetsItsArgument.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

record Cat : Type 1 where
  Ob  : Type 0
  Hom : Ob → Ob → Type 0
  id  : {X : Ob} → Hom X X

record Fun (C D : Cat) : Type 0 where
  obj : C.Ob → D.Ob
  map : {X Y : C.Ob} → C.Hom X Y → D.Hom (obj X) (obj Y)

abbrev map' : {C D : Cat} (F : Fun C D) {X Y : C.Ob} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
map' F h = F.map h

abbrev twice : {C : Cat} (F : Fun C C) (x y : C.Ob) → C.Hom x y → C.Hom (F.obj (F.obj x)) (F.obj (F.obj y))
twice F x y h = map' F (map' F h)

mod _ {C D : Cat} (F : Fun C D) where
  abbrev map'' : {X Y : C.Ob} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
  map'' h = F.map h

abbrev once : {C : Cat} (F : Fun C C) (x y : C.Ob) → C.Hom x y → C.Hom (F.obj x) (F.obj y)
once F x y h = map'' F h

abbrev idAt : {C : Cat} (F : Fun C C) {X : C.Ob} → C.Hom X X
idAt {C = C} F = C.id

abbrev useIdAt : {C : Cat} (F : Fun C C) (x : C.Ob) → C.Hom x x
useIdAt F x = idAt F

abbrev fib : {A : Type 0} {B : A → Type 0} (s : (a : A) → B a) {a : A} → B a → B a
fib s x = x

abbrev useFib : {A : Type 0} (B : A → Type 0) (s : (a : A) → B a) (a : A) → B a → B a
useFib B s a x = fib s x

data Arrow : Type 1 where
  arrow : {C D : Cat} (F : Fun C D) {X Y : C.Ob} → C.Hom X Y → Arrow

abbrev useArrow : {C : Cat} (F : Fun C C) (x : C.Ob) → C.Hom x x → Arrow
useArrow F x h = arrow F h

record Acts : Type 1 where
  act : {C : Cat} (F : Fun C C) {X : C.Ob} → C.Hom X X → ℕ

abbrev useAct : (r : Acts) {C : Cat} (F : Fun C C) (x : C.Ob) → C.Hom x x → ℕ
useAct r F x h = r.act F h

data Loop {C : Cat} (F : Fun C C) {X : C.Ob} (h : C.Hom X X) : Type 0 where
  loop : Loop F h

abbrev useLoop : {C : Cat} (F : Fun C C) (x : C.Ob) (h : C.Hom x x) → Loop F h
useLoop F x h = loop
