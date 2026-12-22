// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a print shows of a twin (spec §4.12). An `abbrev` of a `mod _` block that does not use all the block's parameters is admitted in two
//! items, and a mention of it from inside the block is elaborated to the one that no text can write. A goal gives the `abbrev`'s own name where a text with it can
//! be written, and else its body.

use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const SRC: &str = "\
pub data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

pub data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

pub data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

mod _ (T : Ty) (pf : P T) where
  abbrev pub h : Ty
  h = arr T T

  abbrev pub over : Ty → Ty
  over U = arr T U

  pub lem : Q h
  lem = mkQ (arr T T)

  in-the-block : Q h
  in-the-block = ?

  with-its-own-argument : Q (over unit)
  with-its-own-argument = ?

  mod _ (U : Ty) where
    in-an-inner-block : Q h
    in-an-inner-block = ?

  refused-in-the-block : Q h
  refused-in-the-block = mkQ T

  through-a-helper : Ty
  through-a-helper = let x = helper in ?
    where
      helper : Q h
      helper = lem

mod _ (f : Ty → Ty) (pf : P unit) where
  abbrev pub fid : Ty → Ty
  fid = f

  pub lemf : (T : Ty) → Q (fid T)
  lemf T = mkQ (f T)

at-a-lambda : (T : Ty) → Ty
at-a-lambda T = let x = lemf (λ y. arr y y) (mkP unit) T in ?

at-a-typed-lambda : (T : Ty) → Ty
at-a-typed-lambda T = let x = lemf (λ (y : Ty). arr y y) (mkP unit) T in ?

mod _ (f : 𝕀 → Ty) (pf : P unit) where
  abbrev pub fi : 𝕀 → Ty
  fi = f

  pub lemi : (i : 𝕀) → Q (fi i)
  lemi i = mkQ (f i)

at-a-lambda-over-a-dimension : (i : 𝕀) → Ty
at-a-lambda-over-a-dimension i = let x = lemi (λ j. unit) (mkP unit) i in ?

pub record Ops : Type 0 where
  op : Ty → Ty

mod _ (T : Ty) (pf : P T) where
  abbrev pub ops : Ops
  ops = record { op = λ U. arr T U }

  pub lemo : (U : Ty) → Q (ops.op U)
  lemo U = mkQ (arr T U)

a-field-applied : (T U : Ty) → Ty
a-field-applied T U = let x = lemo T (mkP T) U in ?

refused-outside : (T : Ty) (pf : P T) → Q T
refused-outside T pf = lem T pf

mod _ {ℓ} (A : Type ℓ) (T : Ty) where
  abbrev pub at-a-level : Type (ℓ + 1)
  at-a-level = Type ℓ

  pub data Of : Type (ℓ + 1) → Type (ℓ + 2) where
    of : (X : Type (ℓ + 1)) → Of X

  pub leveled : Of at-a-level
  leveled = of (Type ℓ)

  at-other-levels : Ty
  at-other-levels = let x = lib.App.leveled (Type ℓ) T in ?

written-outside : (T : Ty) (pf : P T) → Q (h T pf)
written-outside T pf = ?

by-the-lemma : (T : Ty) (pf : P T) → Ty
by-the-lemma T pf = let x = lem T pf in ?

by-the-lemma-at-a-term : (T : Ty) (pf : P (arr T T)) → Ty
by-the-lemma-at-a-term T pf = let x = lem (arr T T) pf in ?

nothing-to-name : (T : Ty) → Ty
nothing-to-name T = let x = lem T (mkP T) in ?
";

fn checked() -> Checked {
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        let c = check_with(SRC, "lib.App", modules, options);
        assert!(
            c.stopped.is_none(),
            "{:?}",
            c.stopped.map(|e| e.message.to_string())
        );
        c
    })
}

/// The one goal of `name`, as antt prints it.
fn goal(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    d.goals[0].goal.as_ref().expect("a type").glued.clone()
}

/// The type that the one goal of `name` shows for `entry`.
fn typed(c: &Checked, name: &str, entry: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    let e = (d.goals[0].context.iter()).find(|e| e.name == entry);
    e.expect(entry).ty.as_ref().expect("a type").glued.clone()
}

/// There are twins in this text at all: else the tests below would hold of anything.
#[test]
fn the_text_has_twins() {
    let c = checked();
    let d = c.decls.iter().find(|d| d.name == "h").expect("h");
    assert!(
        d.auxiliary.iter().any(|a| a.name.ends_with("h.@abbrev")),
        "{:?}",
        d.auxiliary.iter().map(|a| &a.name).collect::<Vec<_>>()
    );
}

/// In its block, at the block's own variables: the bare name. So too in a block inside it, and with arguments of the `abbrev`'s own after them.
#[test]
fn in_its_block_the_bare_name() {
    let c = checked();
    assert_eq!(goal(&c, "in-the-block"), "Q h");
    assert_eq!(goal(&c, "with-its-own-argument"), "Q (over unit)");
    assert_eq!(goal(&c, "in-an-inner-block"), "Q h");
    assert_eq!(typed(&c, "through-a-helper", "x"), "Q h");
}

/// Outside the block. What the author wrote there is no twin. What comes from a lemma's type is one, and is written at all the block's parameters where the
/// context has a variable of the right type for each that the twin lacks.
#[test]
fn outside_at_the_whole_telescope() {
    let c = checked();
    assert_eq!(goal(&c, "written-outside"), "Q (h T pf)");
    assert_eq!(typed(&c, "by-the-lemma", "x"), "Q (h T pf)");
    assert_eq!(
        typed(&c, "by-the-lemma-at-a-term", "x"),
        "Q (h (arr T T) pf)"
    );
}

/// An implicit parameter of the block is often "(not in scope)" in a goal: no text there can name it. The type of a later explicit argument settles it, so it is
/// not written either, and the `abbrev` keeps its name. What has to be written has to be named: where no text can name a variable for an explicit parameter, or
/// for an implicit one that the print would write, the body is.
#[test]
fn an_implicit_parameter_that_no_text_can_name() {
    let src = "\
pub data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

pub data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

pub data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

pub data H : (T : Ty) → P T → Type 0 where
  mkH : (T : Ty) (p : P T) → H T p

mod _ {M : Ty} (u : P M) (v : H M u) where
  mod _ (k : Ty) where
    abbrev pub carried : Ty
    carried = arr k k

    pub lem : Q carried
    lem = mkQ (arr k k)

not-in-scope : {M : Ty} (u : P M) (v : H M u) (k : Ty) → Ty
not-in-scope u v k = let x = lem u v k in ?

in-scope : {M : Ty} (u : P M) (v : H M u) (k : Ty) → Ty
in-scope {M} u v k = let x = lem u v k in ?

an-explicit-one : {M : Ty} (u : P M) (v : H M u) (k : Ty) → Ty
an-explicit-one _ v k = let x = lem _ v k in ?

abbrev F : Ty → Type 0
F unit = Ty
F (arr a b) = Ty

mod _ {M : Ty} (f : F M) (u : P M) where
  mod _ (k : Ty) where
    abbrev pub between : Ty
    between = arr k k

    pub lem-between : Q between
    lem-between = mkQ (arr k k)

read-between : {M : Ty} (f : F M) (u : P M) (k : Ty) → Ty
read-between f u k = let x = lem-between f u k in ?

read-between-and-named : {M : Ty} (f : F M) (u : P M) (k : Ty) → Ty
read-between-and-named {M} f u k = let x = lem-between f u k in ?

mod _ {M : Ty} (u : P M) where
  mod _ (k : Ty) where
    abbrev pub one : Ty
    one = arr k k

    pub lem-one : Q one
    lem-one = mkQ (arr k k)

no-choice-moves : {A : Ty} (B : Ty) (a : P A) (b : P B) (k : Ty) → Ty
no-choice-moves B a b k = let x = lem-one a k in ?

the-second-pair : {M : Ty} {N : Ty} (u1 : P M) (v1 : H M u1) (u2 : P N) (v2 : H N u2) (k : Ty) → Ty → Ty
the-second-pair u1 v1 u2 v2 k = let x = lem u2 v2 k in λ u1. ?
";
    let c = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        check_with(src, "lib.App", modules, options)
    });
    assert_eq!(typed(&c, "not-in-scope", "x"), "Q (carried u v k)");
    assert_eq!(typed(&c, "in-scope", "x"), "Q (carried u v k)");
    assert_eq!(typed(&c, "an-explicit-one", "x"), "Q (arr k k)");
    // (`u` settles `M`, but `f` is read before it, and its type mentions `M`: a print would write `{M = M}`, which no text can)
    assert_eq!(typed(&c, "read-between", "x"), "Q (arr k k)");
    assert_eq!(
        typed(&c, "read-between-and-named", "x"),
        "Q (between f u k)"
    );
    // (a variable that can be named, with all that its type wants, goes before one that wants what cannot be: `b`, as before, though `a` was passed)
    assert_eq!(typed(&c, "no-choice-moves", "x"), "Q (one b k)");
    // (`v1` wants `u1`, an explicit argument, which a later binder hides: that choice does not stand, and the next does)
    assert_eq!(typed(&c, "the-second-pair", "x"), "Q (carried u2 v2 k)");
}

/// Where no variable of the context has the type, no text with the name can be written, and a blank would be decided by nothing: the body is.
#[test]
fn else_the_body() {
    let c = checked();
    assert_eq!(typed(&c, "nothing-to-name", "x"), "Q (arr T T)");
    // (the body is a parameter, the argument for it a λ, and an argument of the `abbrev`'s own is left over: it is put in)
    assert_eq!(typed(&c, "at-a-lambda", "x"), "Q (arr T T)");
    assert_eq!(typed(&c, "at-a-typed-lambda", "x"), "Q (arr T T)");
    assert_eq!(typed(&c, "at-a-lambda-over-a-dimension", "x"), "Q unit");
    // (the body is a record value, and a field of it is applied)
    assert_eq!(typed(&c, "a-field-applied", "x"), "Q (arr T U)");
}

/// What is copied in the place of a part is asked about too. Another module's private `abbrev` is printed as its body, and that body cites a sibling's twin: the
/// sibling's name is written.
#[test]
fn in_what_an_unfolding_answers() {
    let blocks = "\
pub data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

pub data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

pub data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

mod _ (T : Ty) (pf : P T) where
  abbrev pub h : Ty
  h = arr T T

  abbrev hid : Ty
  hid = arr h unit

  pub lem : Q hid
  lem = mkQ (arr (arr T T) unit)
";
    let app = "\
from Lib.Blocks use Ty, P, Q, h, lem, arr, unit

there : (T : Ty) (pf : P T) → Ty
there T pf = let x = lem T pf in ?
";
    let c = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let blocks = [("Lib.Blocks".to_string(), blocks.to_string())];
        let modules = &mut MemoryModules(blocks.into_iter().collect());
        let c = check_with(app, "Lib.App", modules, options);
        assert!(
            c.stopped.is_none(),
            "{:?}",
            c.stopped.map(|e| e.message.to_string())
        );
        c
    });
    assert_eq!(typed(&c, "there", "x"), "Q (arr (h T pf) unit)");
}

/// A refusal's sides are folded like a goal. They have no context at hand, so outside the block they show the body.
#[test]
fn in_a_refusal() {
    let c = checked();
    let told = |n: &str| {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        d.errors.first().expect("refused").message.to_string()
    };
    assert!(
        told("refused-in-the-block").contains("`Q h`"),
        "{}",
        told("refused-in-the-block")
    );
    let outside = told("refused-outside");
    assert!(
        outside.contains("`Q (arr T T)`") && !outside.contains('@'),
        "{outside}"
    );
}

/// A twin at other levels than the blocks' own is not written at the blocks' variables, which have their types at the blocks' levels alone.
#[test]
fn not_at_other_levels() {
    let c = checked();
    // (the twin at `ℓ + 1` is `Type (ℓ + 1)`; `at-a-level A T` would be read at `ℓ`, as `Type ℓ`)
    assert_eq!(
        typed(&c, "at-other-levels", "x"),
        "lib.App.Of (Type ℓ) T (Type (ℓ + 1))"
    );
}

/// A stuck call is still shown as a call, though the function's own eliminator cites a sibling by its twin.
#[test]
fn a_stuck_call_is_still_shown_as_a_call() {
    let src = "\
pub data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

pub data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

pub data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

mod _ (T : Ty) (pf : P T) where
  abbrev pub h : Ty
  h = arr T T

  abbrev pub by-cases : Ty → Ty
  by-cases unit = h
  by-cases (arr A B) = arr h A

  in-the-block : (U : Ty) → Q (by-cases U)
  in-the-block U = ?

outside : (T : Ty) (pf : P T) (U : Ty) → Q (by-cases T pf U)
outside T pf U = ?
";
    let c = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        check_with(src, "lib.App", modules, options)
    });
    let normal = |n: &str| {
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        assert!(d.errors.is_empty(), "{n}: {}", d.errors[0].message);
        let shown = d.goals[0].goal.as_ref().expect("a type");
        shown.normal.clone().unwrap_or_else(|| shown.glued.clone())
    };
    assert_eq!(normal("in-the-block"), "Q (by-cases U)");
    assert_eq!(normal("outside"), "Q (by-cases T pf U)");
}
