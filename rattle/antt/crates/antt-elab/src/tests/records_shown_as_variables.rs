// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A solved metavariable whose solution is the record of one variable's projections is shown as that variable (spec §5.2).
//!
//! In each text a function takes a record `u` and then something whose type names `u` through its projections alone. A call in a BODY leaves `u`
//! blank. So the blank is met through a projection, is split into its fields, and each field is solved by a projection of the variable.

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use antt_terms::syntax::{Tm, TmId};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

ap : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
ap f p = λ i. f (p i)

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

data At (A : Type 0) (a : A) : Type 0 where
  at : At A a

P : ℕ → Type 0
P n = ℕ

record M : Type 1 where
  car : Type 0
  op : car → car → car
  one : car

data H (A : Type 0) (op : A → A → A) (one : A) : Type 0 where
  mk : H A op one

abbrev Heap : M → Type 0
Heap u = H u.car u.op u.one

put : (u : M) → Heap u → ℕ
put u h = zero

abbrev Both : ℕ × ℕ → Type 0
Both u = At ℕ u.0 × At ℕ u.1

pair : (u : ℕ × ℕ) → Both u → ℕ
pair u h = zero


first : (u : M) (h : Heap u) → P (put u h) → ℕ
first u h p = zero

both : (u : ℕ × ℕ) (h : Both u) → P (pair u h) → ℕ
both u h p = zero

";

fn check(text: &str) -> Checked {
    check_within(text, u64::MAX)
}

/// [`check`], under a step limit of `steps` if that is less than antt's own.
fn check_within(text: &str, steps: u64) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::under(limits.with_max_steps(steps.min(limits.max_steps)))
        };
        check_file_with(&src, options)
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The type of `name`'s one goal, as stated.
fn goal(c: &Checked, name: &str) -> String {
    let [goal] = &decl(c, name).goals[..] else {
        panic!("{name} has not one goal: {:?}", decl(c, name).errors)
    };
    goal.goal.as_ref().expect("a type").glued.clone()
}

#[track_caller]
fn admitted(c: &Checked, name: &str) {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
}

/// Bare projections in the hypothesis's type, and an `abbrev` on both sides, which must be unfolded since it need not be injective.
#[test]
fn a_blank_found_through_its_projections_is_shown_as_the_variable() {
    let c = check(
        "bare : (w : M) (h : H w.car w.op w.one) → ℕ
bare w h = first _ h ?

folded : (w : M) (h : Heap w) → ℕ
folded w h = first _ h ?
",
    );
    assert_eq!(goal(&c, "bare"), "P (put w h)");
    assert_eq!(goal(&c, "folded"), "P (put w h)");
}

/// η holds at every record type: one with no name, `×`, a record of records, a record with a path for a field. And under whatever the
/// telescope binds: a dimension, the proof of a face.
#[test]
fn at_every_record_type_and_under_every_binder() {
    let c = check(
        "abbrev K : record { x : ℕ; y : ℕ } → Type 0
K u = At ℕ u.x × At ℕ u.y
k : (u : record { x : ℕ; y : ℕ }) (h : K u) → At (record { x : ℕ; y : ℕ }) u → ℕ
k u h p = zero
no-name : (r : record { x : ℕ; y : ℕ }) (h : K r) → ℕ
no-name r h = k _ h ?

product : (r : ℕ × ℕ) (h : Both r) → ℕ
product r h = both _ h ?

record In : Type 0 where
  a : ℕ
  b : ℕ
record Out : Type 0 where
  i : In
  c : ℕ
abbrev N : Out → Type 0
N u = (At ℕ u.i.a × At ℕ u.i.b) × At ℕ u.c
n : (u : Out) (h : N u) → At Out u → ℕ
n u h p = zero
nested : (r : Out) (h : N r) → ℕ
nested r h = n _ h ?

record Loop : Type 0 where
  a : ℕ
  p : a ≡ a
abbrev Lp : Loop → Type 0
Lp u = At ℕ u.a × At (u.a ≡ u.a) u.p
l : (u : Loop) (h : Lp u) → At Loop u → ℕ
l u h p = zero
a-path : (r : Loop) (h : Lp r) → ℕ
a-path r h = l _ h ?

a-dimension : (r : ℕ × ℕ) (h : Both r) (i : 𝕀) → ℕ
a-dimension r h i = both _ h ?

a-face : (r : ℕ × ℕ) (h : Both r) (i : 𝕀) → [ i = 0 ] → ℕ
a-face r h i = [ i = 0 ↦ both _ h ? ]
",
    );
    assert_eq!(goal(&c, "no-name"), "At record {x : ℕ; y : ℕ} r");
    assert_eq!(goal(&c, "product"), "P (pair r h)");
    assert_eq!(goal(&c, "nested"), "At Out r");
    assert_eq!(goal(&c, "a-path"), "At Loop r");
    assert_eq!(goal(&c, "a-dimension"), "P (pair r h)");
    assert_eq!(goal(&c, "a-face"), "P (pair r h)");
}

/// A field at a record type with no field is filled with `record {}`, whatever stands in the other fields. That is `r.u` by the same η.
#[test]
fn a_field_whose_type_has_one_element_says_nothing_against_it() {
    let c = check(
        "record WithUnit : Type 0 where
  a : ℕ
  u : record {}
abbrev W : WithUnit → Type 0
W u = At ℕ u.a
f : (u : WithUnit) (h : W u) → At WithUnit u → ℕ
f u h p = zero
t : (r : WithUnit) (h : W r) → ℕ
t r h = f _ h ?
",
    );
    assert_eq!(goal(&c, "t"), "At WithUnit r");
}

/// A projection goes by the field's name. So the literal reads as the record of `w`'s projections where `w` is of a richer record type, and where it is
/// of the same record type at another parameter, which no field's type mentions. In both `w` is no element of the blank's type: its declared
/// type and the blank's are two trees. At the same parameter they are one.
#[test]
fn a_variable_of_another_type_is_not_shown_for_the_record() {
    let c = check(
        "record Richer : Type 1 where
  car : Type 0
  op : car → car → car
  one : car
  more : car

richer : (w : Richer) (h : H w.car w.op w.one) → ℕ
richer w h = first _ h ?

record Ph (A : Type 0) : Type 0 where
  n : ℕ
  m : ℕ
abbrev K : Ph ℕ → Type 0
K u = At ℕ u.n × At ℕ u.m
k : (u : Ph ℕ) (h : K u) → At (Ph ℕ) u → ℕ
k u h p = zero
phantom : (w : Ph (ℕ → ℕ)) (h : At ℕ w.n × At ℕ w.m) → ℕ
phantom w h = k _ h ?

the-same : (w : Ph ℕ) (h : At ℕ w.n × At ℕ w.m) → ℕ
the-same w h = k _ h ?
",
    );
    assert_eq!(
        goal(&c, "richer"),
        "P (put record {car = w.car; op = w.op; one = w.one} h)"
    );
    assert_eq!(goal(&c, "phantom"), "At (Ph ℕ) record {n = w.n; m = w.m}");
    assert_eq!(goal(&c, "the-same"), "At (Ph ℕ) w");
}

/// The variable's declared type stands under the binders before it, and the blank's under all of them: here both mention `A`, which is bound first,
/// and `w` is followed by two more.
#[test]
fn the_two_types_may_mention_an_earlier_binder() {
    let c = check(
        "f : (A : Type 0) (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
f A u h p = zero
t : (A : Type 0) (w : A × A) (n : ℕ) (h : At A w.0 × At A w.1) → ℕ
t A w n h = f A _ h ?
",
    );
    assert_eq!(goal(&c, "t"), "At (A × A) w");
}

/// What is solved is filled in before the two types are held together: in the first text the blank's type is `?A × ?A`, and in the second its closed type
/// ends in a solved metavariable past the telescope. And a line of the context is filled in as the goal is.
#[test]
fn the_two_types_and_a_goals_lines_are_filled_in() {
    let c = check(
        "poly : {A : Type 0} (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
poly u h p = zero

a-solved-blank-in-the-type : (r : ℕ × ℕ) (h : At ℕ r.0 × At ℕ r.1) → ℕ
a-solved-blank-in-the-type r h = poly _ h ?

past-the-telescope : (k : ℕ × ℕ) (h : (n : ℕ) → Both k) → ℕ
past-the-telescope k h = let u : _ = _ in let a : At (ℕ → ℕ × ℕ) u = at in let g : (n : ℕ) → Both (u n) = h in let z : ℕ → At (ℕ → ℕ × ℕ) u = λ u. ? in zero

a-line : (r : ℕ × ℕ) (h : Both r) → ℕ
a-line r h = let q : At ℕ (pair _ h) = at in both r h ?
",
    );
    assert_eq!(goal(&c, "a-solved-blank-in-the-type"), "At (ℕ × ℕ) r");
    assert_eq!(goal(&c, "past-the-telescope"), "At (ℕ → ℕ × ℕ) (λ x. k)");
    let d = decl(&c, "a-line");
    let entry = (d.goals[0].context.iter())
        .find(|e| e.name == "q")
        .expect("a line");
    assert_eq!(entry.ty.as_ref().expect("a type").glued, "At ℕ (pair r h)");
}

/// One variable, and each field its own projection.
#[test]
fn two_variables_or_other_fields_are_no_record_of_projections() {
    let c = check(
        "two : (r s : ℕ × ℕ) (h : At ℕ r.0 × At ℕ s.1) → ℕ
two r s h = both _ h ?

swapped : (r : ℕ × ℕ) (h : At ℕ r.1 × At ℕ r.0) → ℕ
swapped r h = both _ h ?
",
    );
    assert_eq!(goal(&c, "two"), "P (pair (r.0, s.1) h)");
    assert_eq!(goal(&c, "swapped"), "P (pair (r.1, r.0) h)");
}

/// Only a variable is shown for its record. An application is not, be it of a variable of the context to a constant, to a dimension, or to
/// a binder of the solution's own (`λ x. r x`, which would want Π's η as well).
#[test]
fn an_application_is_not_shown_for_the_record() {
    let c = check(
        "to-a-constant : (f : ℕ → M) (h : Heap (f zero)) → ℕ
to-a-constant f h = first _ h ?

to-a-dimension : (r : ℕ × ℕ) (q : r ≡ r) (h : (i : 𝕀) → Both (q i)) (i : 𝕀) → ℕ
to-a-dimension r q h i = both _ (h i) ?

abbrev Each : (ℕ → ℕ × ℕ) → Type 0
Each u = (n : ℕ) → At ℕ (u n).0 × At ℕ (u n).1
each : (u : ℕ → ℕ × ℕ) (h : Each u) → At (ℕ → ℕ × ℕ) u → ℕ
each u h p = zero
to-its-own-binder : (r : ℕ → ℕ × ℕ) (h : Each r) → ℕ
to-its-own-binder r h = each _ h ?
",
    );
    assert_eq!(
        goal(&c, "to-a-constant"),
        "P (put record {car = (f 0).car; op = (f 0).op; one = (f 0).one} h)"
    );
    assert_eq!(
        goal(&c, "to-a-dimension"),
        "P (pair ((q i).0, (q i).1) (h i))"
    );
    assert_eq!(
        goal(&c, "to-its-own-binder"),
        "At (ℕ → ℕ × ℕ) (λ x. ((r x).0, (r x).1))"
    );
}

/// A refusal writes the record of a term's projections as the term, where its other side has the same call of that term.
#[test]
fn a_refusal_spells_a_record_as_its_other_side_does() {
    let c = check(
        "data E (n : ℕ) : Type 0 where
  e : E n

two : (u v : M) → Heap u → Heap v → ℕ → ℕ
two u v h k n = n

law : (u v : M) (h : Heap u) (k : Heap v) → E (two u v h k zero)
law u v h k = e

t : (f : ℕ → M) (h : Heap (f zero)) (k : Heap (f (suc zero))) → E (two (f zero) (f (suc zero)) h k (suc zero))
t f h k = law _ _ h k

rich : (f : ℕ → (ℕ × ℕ × ℕ)) (h : Both ((f zero).0, (f zero).1)) → E (pair ((f zero).0, (f zero).1) h) → ℕ
rich f h x = x
",
    );
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    let both =
        "expected type `E (two (f 0) (f 1) h k 1)`, but this has type `E (two (f 0) (f 1) h k 0)`";
    assert!(said("t").contains(both), "{}", said("t"));
    let kept = "`E (pair ((f 0).0, (f 0).1) h)`";
    assert!(said("rich").contains(kept), "{}", said("rich"));
}

/// The variable may be one that the solution binds itself, past the blank's telescope: a blank of a function type that was met applied.
#[test]
fn the_variable_may_be_a_binder_of_the_solution() {
    let c = check(
        "abbrev Each : (ℕ × ℕ → ℕ × ℕ) → Type 0
Each u = (p : ℕ × ℕ) → At ℕ (u p).0 × At ℕ (u p).1
each : (u : ℕ × ℕ → ℕ × ℕ) (h : Each u) → At (ℕ × ℕ → ℕ × ℕ) u → ℕ
each u h p = zero
t : (h : (p : ℕ × ℕ) → At ℕ p.0 × At ℕ p.1) → ℕ
t h = each _ h ?
",
    );
    assert_eq!(goal(&c, "t"), "At (ℕ × ℕ → ℕ × ℕ) (λ x. x)");
}

/// A goal is recorded when its hole is met, and the solutions are judged when the task ends. The blank is solved before the hole is met, or after
/// it; or it is a second blank, which a comparison with the first one solves; or the declaration is refused after the hole.
#[test]
fn a_goal_is_filled_in_with_the_variable_whenever_the_blank_was_solved() {
    let c = check(
        "before : (w : M) (h : Heap w) → ℕ
before w h = first _ h ?

last : (u : M) → P (put u mk) → Heap u → ℕ
last u p h = zero
after : (w : M) (h : Heap w) → ℕ
after w h = last _ ? h

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a
Q : ℕ × ℕ → Type 0
Q u = ℕ
two : (u v : ℕ × ℕ) → Both u → Eq (ℕ × ℕ) u v → Q v → ℕ
two u v h e q = zero
second : (z : ℕ) (r : ℕ × ℕ) (h : Both r) → ℕ
second z r h = two _ _ h rfl ?

refused : (w : M) (h : Heap w) → ℕ
refused w h = first _ h ? zero
",
    );
    assert_eq!(goal(&c, "before"), "P (put w h)");
    assert_eq!(goal(&c, "after"), "P (put w mk)");
    assert_eq!(goal(&c, "second"), "Q r");
    assert_eq!(goal(&c, "refused"), "P (put w h)");
    assert_eq!(decl(&c, "refused").status, Status::Rejected);
}

/// Also in a type that mentions `Prim.tr`, which the display tidies.
#[test]
fn a_goal_that_is_tidied_names_no_solved_metavariable() {
    let c = check(
        "moved : (u : M) (h : Heap u) (a b : ℕ) (e : Prim.Id ℕ a b) → P (Prim.tr ℕ a (λ _. ℕ) b e (put u h)) → ℕ
moved u h a b e p = zero
t : (w : M) (h : Heap w) (a b : ℕ) (e : Prim.Id ℕ a b) → ℕ
t w h a b e = moved _ h a b e ?
",
    );
    let goal = goal(&c, "t");
    assert!(goal.contains("put w h") && !goal.contains('?'), "{goal}");
}

/// A blank in a signature is respelled before the body is read.
#[test]
fn a_blank_in_a_signature_is_shown_as_the_variable() {
    let c = check(
        "t : (w : M) (h : Heap w) → P (put _ h)
t w h = ?
",
    );
    assert_eq!(goal(&c, "t"), "P (put w h)");
}

/// What the author defined is not what the text left to a comparison: a `where` function whose body is the record of its argument's projections is
/// shown as it computes.
#[test]
fn a_definition_of_the_authors_is_shown_as_it_is() {
    let c = check(
        "t : (r : ℕ × ℕ) (h : Both r) → ℕ
t r h = both (again r) h ?
  where
    again : ℕ × ℕ → ℕ × ℕ
    again s = (s.0 , s.1)
",
    );
    assert_eq!(goal(&c, "t"), "P (pair (r.0, r.1) h)");
}

/// Whether a record literal stands anywhere in `t`.
fn holds_a_literal(c: &Checked, t: TmId) -> bool {
    let ts = c.globals.terms();
    let (mut todo, mut seen) = (vec![t], crate::hash::Set::<TmId>::default());
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if matches!(ts.get(t), Tm::Rec(_)) {
            return true;
        }
        ts.each_child(t, &mut |part| todo.push(part));
    }
    false
}

/// What goes to the kernel holds the term and not the record of its fields, in a type and in a body.
#[test]
fn the_kernels_term_holds_no_record() {
    let c = check(
        "abbrev t : (w : M) (h : Heap w) → P (put _ h) → ℕ
t w h p = put _ h
",
    );
    admitted(&c, "t");
    let d = c.lookup_written("t").expect("admitted");
    let def = c.globals.def(d).expect("admitted");
    let antt_terms::globals::DefBody::Checked(body) = def.body else {
        panic!("an `abbrev` has its body")
    };
    assert!(!holds_a_literal(&c, def.ty) && !holds_a_literal(&c, body));
}

/// The record stays where the term has another type or is a call, and goes for a nested record and a field of a variable.
#[test]
fn a_term_stands_for_its_record_at_the_same_type_alone() {
    let c = check(
        "record Richer : Type 1 where
  car : Type 0
  op : car → car → car
  one : car
  more : ℕ

record Two : Type 1 where
  l : M
  r : M

two : (u : Two) → Heap u.l → Heap u.r → ℕ
two u h k = zero

made : ℕ → M
made n = record { car = ℕ; op = λ a b. a; one = n }

abbrev richer : (w : Richer) → H w.car w.op w.one → ℕ
richer w h = put _ h

abbrev nested : (w : Two) → Heap w.l → Heap w.r → ℕ
nested w h k = two _ h k

abbrev field : (w : Two) → Heap w.l → ℕ
field w h = put _ h

abbrev call : (n : ℕ) → Heap (made n) → ℕ
call n h = put _ h
",
    );
    for (name, stays) in [
        ("richer", true),
        ("nested", false),
        ("field", false),
        ("call", true),
    ] {
        admitted(&c, name);
        let def = (c.globals.def(c.lookup_written(name).expect("admitted"))).expect("admitted");
        let antt_terms::globals::DefBody::Checked(body) = def.body else {
            panic!("an `abbrev` has its body")
        };
        assert_eq!(holds_a_literal(&c, body), stays, "{name}");
    }
}

/// Index unification takes `w` against `(a , b)` as it takes `(w.0, w.1)`. The blank stands in a signature, in a `let` of each of two clauses, and in
/// a transparent body that a later declaration matches on.
#[test]
fn a_match_at_a_blank_that_is_such_a_record_is_admitted() {
    let c = check(
        "data Tg : (u : ℕ × ℕ) → Both u → Type 0 where
  tg : (a b : ℕ) (g : Both (a , b)) → Tg (a , b) g

mod _ (w : ℕ × ℕ) (h : Both w) where
  in-a-signature : Tg _ h → ℕ
  in-a-signature (tg a b g) = a

  in-two-clauses : L ℕ → Tg (w.0 , w.1) h → ℕ
  in-two-clauses nil y = let x : Tg _ h = y in elim x [ tg a b g ↦ a ]
  in-two-clauses (cons c cs) y = let x : Tg _ h = y in elim x [ tg a b g ↦ b ]

abbrev T : (w : ℕ × ℕ) (h : Both w) → Type 0
T w h = Tg _ h

mod _ (w : ℕ × ℕ) (h : Both w) where
  in-an-earlier-body : T w h → ℕ
  in-an-earlier-body (tg a b g) = a
",
    );
    for name in ["in-a-signature", "in-two-clauses", "in-an-earlier-body"] {
        admitted(&c, name);
    }
}

const BIND: &str = "\
mkp : {A : Type 0} → A → A × A
mkp a = (a , a)

bind : {A : Type 0} → A → (A → ℕ) → ℕ
bind a f = f a

";

/// `last` under `n` binders `p1` … `pn`, each of the type of pairs of the one before: the type of the `n`-th, written out, has 2ⁿ⁺¹ leaves.
fn under_binds(n: usize, last: &str) -> String {
    let binds = (1..=n).map(|i| match i {
        1 => "bind (mkp zero) (λ p1. ".to_string(),
        _ => format!("bind (mkp p{}) (λ p{i}. ", i - 1),
    });
    binds.collect::<String>() + last + &")".repeat(n)
}

/// The blank's closed type is not filled in whole: that writes each entry of its telescope out once for each mention, and met the step limit at
/// 24 binders. A finished text stays under 100,000 steps. With a goal, each reading and each filling in stops at the display's ceiling.
#[test]
fn a_blank_under_many_binders_costs_no_more_than_the_displays_ceilings() {
    let with = |last: &str| {
        let nest = under_binds(24, last);
        check(&format!(
            "{BIND}t : (r : ℕ × ℕ) (h : Both r) → ℕ\nt r h = {nest}\n"
        ))
    };
    let finished = with("pair _ h");
    admitted(&finished, "t");
    assert!(decl(&finished, "t").steps.elaboration < 100_000);
    let sketch = with("both _ h ?");
    assert_eq!(decl(&sketch, "t").status, Status::HasHoles);
    let steps = decl(&sketch, "t").steps.elaboration;
    assert!(steps < 500_000, "{steps}");
}

/// Nor are the two types that are held together filled in where they could be larger than a value that is shown. The second blank's type is the type
/// of the sixteenth binder, 2¹⁷ leaves if written out. It is judged because the declaration has a goal, elsewhere. The same text without the goal
/// costs as much to elaborate, so the difference is what the goal costs, with all that is judged for it.
#[test]
fn a_blank_of_a_type_too_large_to_show_is_left_as_it_is() {
    let steps = |first: &str, status: Status| {
        let nest = under_binds(16, "f _ (mk2 p16) at");
        let c = check(&format!(
            "{BIND}mk2 : {{A : Type 0}} (u : A × A) → At A u.0 × At A u.1
mk2 u = (at , at)

f : {{A : Type 0}} (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
f u h p = zero

fst : ℕ → ℕ → ℕ
fst a b = a

t : (r : ℕ × ℕ) (h : Both r) (q : P (pair r h)) → ℕ
t r h q = fst (both _ h {first}) ({nest})
"
        ));
        assert_eq!(decl(&c, "t").status, status, "{:?}", decl(&c, "t").errors);
        decl(&c, "t").steps.elaboration
    };
    let (sketch, finished) = (steps("?", Status::HasHoles), steps("q", Status::Admitted));
    assert!(sketch < finished + 100_000, "{sketch} against {finished}");
}

/// `w`'s parameter and the blank's are equal only by a computation of 10⁸ steps, or are not equal, and no field mentions them: the
/// texts are admitted in few steps, and a goal shows the record. Where the two are spelled alike, it shows `w`.
#[test]
fn two_types_that_only_a_long_computation_tells_apart_are_not_compared() {
    let c = check(
        "infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infixl 7 ◌*◌
◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + (m * n)

abbrev n10 : ℕ
n10 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))

record Ph (n : ℕ) : Type 0 where
  a : ℕ
  b : ℕ

abbrev K : (n : ℕ) → Ph n → Type 0
K n u = At ℕ u.a × At ℕ u.b

k : (n : ℕ) (u : Ph n) → K n u → ℕ
k n u h = zero

kh : (n : ℕ) (u : Ph n) → K n u → At (Ph n) u → ℕ
kh n u h p = zero

same : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
unfolding ◌+◌ ◌*◌
same w h = k (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10)) _ h

other : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
unfolding ◌+◌ ◌*◌
other w h = k (suc (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10))) _ h

same-shown : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
unfolding ◌+◌ ◌*◌
same-shown w h = kh (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10)) _ h ?

other-shown : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
unfolding ◌+◌ ◌*◌
other-shown w h = kh (suc (n10 * n10 * n10 * n10 * (n10 * n10 * n10 * n10))) _ h ?

spelled-alike : (w : Ph (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10)) (h : At ℕ w.a × At ℕ w.b) → ℕ
unfolding ◌+◌ ◌*◌
spelled-alike w h = kh (n10 * n10 * n10 * n10 * n10 * n10 * n10 * n10) _ h ?
",
    );
    for name in ["same", "other"] {
        admitted(&c, name);
        let steps = &decl(&c, name).steps;
        assert!(steps.kernel < 1_000 && steps.elaboration < 1_000, "{name}");
    }
    for name in ["same-shown", "other-shown"] {
        assert!(
            goal(&c, name).ends_with(" record {a = w.a; b = w.b}"),
            "{name}"
        );
        assert!(decl(&c, name).steps.elaboration < 2_000, "{name}");
    }
    assert!(goal(&c, "spelled-alike").ends_with(") w"));
}

/// However many such solutions a task has.
#[test]
fn many_such_solutions_are_shown_as_variables() {
    let with = |blanks: usize| {
        // (each `x` hides the one before: a goal would name one in place of the record)
        let lets = "let x : ℕ = pair _ h in ".repeat(blanks - 1) + "let x : ℕ = zero in ";
        check(&format!(
            "t : (r : ℕ × ℕ) (h : Both r) → ℕ\nt r h = {lets}both _ h ?\n"
        ))
    };
    assert_eq!(goal(&with(256), "t"), "P (pair r h)");
    assert_eq!(goal(&with(257), "t"), "P (pair r h)");
    // (a blank of a type with one element is solved by `record {}`, which is the record of nothing's projections)
    let units: String = (1..=300)
        .map(|i| format!("let u{i} : record {{}} = _ in "))
        .collect();
    let c = check(&format!(
        "t : (r : ℕ × ℕ) (h : Both r) → ℕ\nt r h = {units}both _ h ?\n"
    ));
    assert_eq!(goal(&c, "t"), "P (pair r h)");
}

/// A draft: `blanks` lines `let xᵢ : P (pair _ h) = q0`, then `holes` holes, under `hypotheses` hypotheses.
fn draft(blanks: usize, holes: usize, hypotheses: usize) -> String {
    let over = |n: usize, each: &dyn Fn(usize) -> String| (0..n).map(each).collect::<String>();
    format!(
        "t : (r : ℕ × ℕ) (h : Both r){} → ℕ\nt r h{} = {}{}zero\n",
        over(hypotheses, &|i| format!(" (q{i} : P (pair r h))")),
        over(hypotheses, &|i| format!(" q{i}")),
        over(blanks, &|i| format!("let x{i} : P (pair _ h) = q0 in ")),
        over(holes, &|i| format!("let y{i} : P zero = ? in ")),
    )
}

/// Of the lines `xᵢ` of `t`'s goal number `at`: how many show the variable, and how many the record.
fn lines_of(c: &Checked, at: usize) -> (usize, usize) {
    let lines = (decl(c, "t").goals[at].context.iter()).filter(|e| e.name.starts_with('x'));
    let types: Vec<&str> = lines
        .map(|e| &*e.ty.as_ref().expect("a type").glued)
        .collect();
    let showing = |ty: &str| types.iter().filter(|t| **t == ty).count();
    (showing("P (pair r h)"), showing("P (pair (r.0, r.1) h)"))
}

/// Each goal of a draft shows the variable on each line, also in a large one under a low step limit.
#[test]
fn the_goals_of_a_large_draft_show_the_variables() {
    let small = check(&draft(8, 24, 20));
    for at in 0..24 {
        assert_eq!(lines_of(&small, at), (8, 0), "goal {at}");
    }
    let large = check_within(&draft(128, 150, 128), 5_000_000);
    let t = decl(&large, "t");
    assert_eq!(t.status, Status::HasHoles, "{:?}", t.errors);
    assert_eq!(t.goals.len(), 150);
    for at in 0..150 {
        assert_eq!(lines_of(&large, at), (128, 0), "goal {at}");
    }
}

/// The print that this was built for, in a made-up text of its shape. A function of a block takes the block's `Hp` and `A` and uses neither,
/// so the recursive call that a fired clause leaves tells nothing of them, and the printer takes for each a variable of the context that has its
/// declared type. It holds the types against each other as terms: `Both 𝓤` and `Both (𝓤.0, 𝓤.1)` differ. What is printed is admitted.
#[test]
fn an_argument_that_nothing_tells_is_found_once_the_told_one_is_the_variable() {
    let c = check(
        "mod _ (𝓤 : ℕ × ℕ) (Hp : Both 𝓤) (A : Both 𝓤 × ℕ) where
  cnt : L ℕ → Both 𝓤 → ℕ
  cnt nil w = zero
  cnt (cons x xs) w = suc (cnt xs w)

stated : (𝓤 : ℕ × ℕ) (Hp : Both 𝓤) (A : Both 𝓤 × ℕ) (w : Both 𝓤) (x : ℕ) (xs : L ℕ) → ℕ
unfolding cnt
stated 𝓤 Hp A w x xs = let e : cnt _ Hp A (cons x xs) w ≡ suc zero = ap suc ? in zero

back : (𝓤 : ℕ × ℕ) (Hp : Both 𝓤) (A : Both 𝓤 × ℕ) (w : Both 𝓤) (x : ℕ) (xs : L ℕ) → cnt 𝓤 Hp A xs w ≡ 0 → ℕ
unfolding cnt
back 𝓤 Hp A w x xs q = let e : cnt _ Hp A (cons x xs) w ≡ suc zero = ap suc q in zero
",
    );
    assert_eq!(goal(&c, "stated"), "cnt 𝓤 Hp A xs w ≡ 0");
    admitted(&c, "back");
}

/// A tuple that the text writes is shown as written, also where its check waited under a `let`.
#[test]
fn a_written_tuple_whose_check_waited_under_a_let_is_shown_as_written() {
    let c = check(
        "at-both : {A : Type 0} (a : A) → A → (F : A → Type 0) → F a → ℕ
at-both _ _ _ _ = zero

waited : ℕ × ℕ → ℕ
waited u = let z = zero in at-both (u.0, u.1) u (At (ℕ × ℕ)) ?
",
    );
    assert_eq!(goal(&c, "waited"), "At (ℕ × ℕ) (u.0, u.1)");
}
