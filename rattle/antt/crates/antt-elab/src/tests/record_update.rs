// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `record r { f = e }` refuses. What it admits: fixtures/surface/accept/records/RecordUpdate.antt.

use super::modules::run_as;

const LIB: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
    pub record W : Type 0 where\n  pub a : N\n  pub b : N\n\n\
    pub record Shut : Type 0 where\n  pub a : N\n  b : N\n\n\
    pub record Box (A : Type 0) : Type 0 where\n  pub it : A\n  pub k : N\n";

/// A literal that keeps two fields of a value of its own type is shown as an update, which reads back. Not at another parameter, nor for one field.
#[test]
fn a_goal_shows_an_update() {
    let head = "from lib.Low use N, z, s\n\nrecord T : Type 0 where\n  a : N\n  b : N\n  c : N\n\nrecord In : Type 0 where\n  t : T\n\n\
                record B (A : Type 0) : Type 0 where\n  it : A\n  k : N\n  l : N\n\ndata P {A : Type 0} (x : A) : Type 0 where\n\n\
                data L {ℓ} (A : Type ℓ) : Type ℓ where\n\nabbrev M : Type 0\nM = N\n\n";
    let rows = [
        (
            "(i : In)",
            "T",
            "a = z; b = i.t.b; c = i.t.c",
            "(record i.t {a = 0})",
        ),
        (
            "(x : B N)",
            "B N",
            "it = z; k = x.k; l = x.l",
            "(record x {it = 0})",
        ),
        (
            "(x : B (L M × M))",
            "B (L N × N)",
            "it = x.it; k = z; l = x.l",
            "(record x {k = 0})",
        ),
        (
            "(x : B T)",
            "B N",
            "it = z; k = x.k; l = x.l",
            "record {it = 0; k = x.k; l = x.l}",
        ),
        (
            "(x y : T)",
            "T",
            "a = z; b = x.b; c = y.c",
            "record {a = 0; b = x.b; c = y.c}",
        ),
    ];
    for (binders, ty, fields, shown) in rows {
        let stated = format!("P {{A = {ty}}} (record {{ {fields} }})");
        let c = run_as(
            &[("lib.Low", LIB)],
            "lib.App",
            &format!("{head}f : {binders} → {stated}\nf = ?\n"),
        );
        let goal = &c.decls.last().expect("f").goals[0];
        let goal = &goal.goal.as_ref().expect("a goal").glued;
        assert!(goal.ends_with(&format!(" {shown}")), "{goal}");
        let pasted = format!("{head}f : ({binders} → {stated}) → {goal}\nf g = g\n");
        let c = run_as(&[("lib.Low", LIB)], "lib.App", &pasted);
        assert!(c.decls.iter().all(|d| d.errors.is_empty()), "{goal}");
    }
    // (of variables of the context: at the parameter that the line of `x` shows, and not at another)
    for (at, shown) in [("A", "(record x {k = 0})"), ("C", "m = x.m}")] {
        let text = format!(
            "{head}record K (A : Type 0) : Type 0 where\n  k : N\n  l : N\n  m : N\n\n\
             f : (A C : Type 0) (x : K A) → P {{A = K {at}}} (record {{ k = z; l = x.l; m = x.m }})\nf A C x = ?\n"
        );
        let c = run_as(&[("lib.Low", LIB)], "lib.App", &text);
        let goal = c.decls.last().expect("f").goals[0].goal_text();
        assert!(goal.ends_with(shown), "{goal}");
    }
}

#[test]
fn an_update_is_refused_where_its_literal_is() {
    let rows = [
        (
            "f : W → W\nf w = record w { c = z }",
            "`c` is not a field of record `W` — its fields are `a`, `b`",
        ),
        (
            "record In : Type 0 where\n  w : W\n  open w use b\n\nf : In → In\nf i = record i { a = z }",
            "`a` is not a field of record `In`. A record further in has one: write `w.a = …`",
        ),
        // a way to a field further in
        (
            "record In : Type 0 where\n  w : W\n  open w use *\n\nf : In → In\nf i = record i { a = z; w.a = z }",
            "field `w.a` is given twice",
        ),
        (
            "f : Box W → Box W\nf x = record x { it.a = z; it = x.it }",
            "`it.a` lies inside the field `it`, which this update gives whole",
        ),
        (
            "f : Box W → Box W\nf x = record x { it = x.it; it.a = z }",
            "`it.a` lies inside the field `it`, which this update gives whole",
        ),
        (
            "f : Box W → Box W\nf x = record x { it.c = z }",
            "record `W` has no field `c`",
        ),
        (
            "f : Box W → Box W\nf x = record x { k.a = z }",
            "`.a` projects from a record, but this has type `N`",
        ),
        (
            "f : Box Shut → Box Shut\nf x = record x { it.a = z }",
            "private",
        ),
        (
            "f : Box Shut → Box Shut\nf x = record x { it.b = z }",
            "private",
        ),
        (
            "record D : Type 1 where\n  A : Type 0\n  b : Box A\n\nf : D → D\nf d = record d { A = N; b.k = z }",
            "give the field `b` whole",
        ),
        (
            "record D : Type 1 where\n  A : Type 0\n  x : A\n\nrecord E : Type 1 where\n  d : D\n\nf : E → E\nf e = record e { d.A = N }",
            "give the field `d.x` too: its type names `d.A`",
        ),
        (
            "record In : Type 0 where\n  w : W\n  open w use *\n\nf : In → In\nf i = record i { c = z }",
            "its fields are `w`, `a`, `b`",
        ),
        (
            "f : Box W\nf = record { it.a = z; it.b = z; k = z }",
            "expected a field name",
        ),
        (
            "f : W → W\nf w = record w { a = z; a = z }",
            "field `a` is given twice",
        ),
        (
            "f : W → W\nf w = record w { a = w }",
            "expected type `N`, but this has type `W`",
        ),
        ("f : Shut → Shut\nf w = record w { a = z }", "private"),
        (
            "f : N → N\nf n = record n { a = z }",
            "which is not a record type",
        ),
        (
            "f : N → N\nf n = let m = record n { a = z } in n",
            "which is not a record type",
        ),
        (
            "f : W → W\nf w = record w { a = z, b = z }",
            "are parted by `;`",
        ),
        // the type does not change
        (
            "f : Box N → Box W\nf x = record x { it = record { a = z; b = z } }",
            "expected type `Box W`",
        ),
        (
            "f : W → N\nf w = record w { a = z }",
            "expected type `N`, but this has type `W`",
        ),
        // a value that states no type
        (
            "f : N\nf = (record (record { a = z; b = z }) { a = z }).a",
            "needs a type here",
        ),
        // it is no type, no pattern, and takes one name or one bracket group
        ("f : W → W\nf w = record w { a : N }", "expected `=`"),
        (
            "f : W → N\nf (record w { a = x }) = x",
            "this is not a pattern",
        ),
        ("f : W → N\nf = λ record w { a = x }. x", "expected `{`"),
        (
            "f : (N → W) → W\nf g = record g z { a = z }",
            "expected `{`",
        ),
        ("f : N → W\nf n = record (f n) { a = z }", "smaller"),
    ];
    let mut off = Vec::new();
    for (text, wanted) in rows {
        let entry = format!("from c.Lib use N, z, s, W, Shut, Box\n\n{text}\n");
        let c = run_as(&[("c.Lib", LIB)], "c.App", &entry);
        let said: Vec<String> = (c.stopped.iter().map(|e| e.words().into_owned()))
            .chain((c.decls.iter().flat_map(|d| &d.errors)).map(|e| e.message.to_string()))
            .collect();
        if !said.first().is_some_and(|first| first.contains(wanted)) {
            off.push(format!("{text}\nwanted: {wanted:?}\nsaid: {said:#?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n\n"));
}

#[test]
fn the_value_may_be_a_dotted_name() {
    let text = "from c.Lib use N, z, W, Box\n\nf : Box W → Box W\nf x = record x { it = record x.it { a = z } }\n";
    let c = run_as(&[("c.Lib", LIB)], "c.App", text);
    assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.errors.is_empty()));
}

/// The updated field waits for its type as a kept field does: nothing reads it at a type that it turns out not to have.
#[test]
fn an_updated_field_waits_for_its_type() {
    let text = "from c.Lib use N, z, s, W, Box\n\nabbrev F : N → Type 0\nF z = W\nF (s _) = Box N\n\n\
        record D : Type 0 where\n  n : N\n  v : F n\n\nabbrev H : (n : N) → F n → N\nH z v = v.a\nH (s _) v = v.k\n\n\
        abbrev d : D\nd = record { n = z; v = record { a = z; b = z } }\n\n\
        g : (d : D) → Prim.Id N d.n (s z) → Prim.Id N (H d.n d.v) z → N\ng _ _ _ = z\n\n\
        f : N\nf = g (record d { n = _; v.a = z }) Prim.refl Prim.refl\n";
    let c = run_as(&[("c.Lib", LIB)], "c.App", text);
    let f = c.decls.last().expect("f");
    assert_eq!(
        f.errors[0].kind,
        crate::elab::error::ElabErrorKind::TypeMismatch
    );
}

/// The old value is bound once under a dotted label too, where the update by hand writes it twice.
#[test]
fn a_nest_of_dotted_updates_computes_each_value_once() {
    let nest = (0..40).fold("x".to_string(), |r, k| {
        format!("(record {r} {{ it.{} = z }})", ["a", "b"][k % 2])
    });
    let text = format!(
        "from c.Lib use N, z, W, Box\n\n\
         f : (x : Box W) → Prim.Id (Box W) {nest} (record {{ it = record {{ a = z; b = z }}; k = x.k }})\nf x = Prim.refl\n"
    );
    let c = run_as(&[("c.Lib", LIB)], "c.App", &text);
    assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.errors.is_empty()));
}

/// The old value is bound once: forty updates, one inside the other, are forty records.
#[test]
fn a_nest_of_updates_computes_each_value_once() {
    let nest = (0..40).fold("w".to_string(), |r, k| {
        format!("(record {r} {{ {} = z }})", ["a", "b"][k % 2])
    });
    let text = format!(
        "from c.Lib use N, z, Box\n\nrecord T : Type 0 where\n  a : N\n  b : N\n  c : N\n  d : N\n\n\
         f : (w : T) → Prim.Id T {nest} (record {{ a = z; b = z; c = w.c; d = w.d }})\nf w = Prim.refl\n"
    );
    let c = run_as(&[("c.Lib", LIB)], "c.App", &text);
    assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.errors.is_empty()));
}
