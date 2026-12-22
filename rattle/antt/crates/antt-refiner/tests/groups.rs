// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Groups through the core, with the kernel behind the door.

mod common;

use antt_tree::call::{Answer, Around, Tactic, Tactics, Task};
use antt_tree::finding::{BlankOrigin, KernelKind, Kind, Meta};
use antt_tree::made::{Made, Signature};
use antt_tree::rows::{How, Kernel};
use antt_tree::syntax::CallId;
use antt_tree::{Item, Place, Tree};
use common::T::{self, Blank, Hole, N, Type};
use common::{HERE, World, app, here, lam, pi};

struct NoTactics;

impl Tactics for NoTactics {
    fn tactic(&self, _: Item) -> Option<&Tactic> {
        None
    }
    fn run(&self, _: &Tree, _: CallId, _: &Task, _: &mut dyn Around) -> Answer {
        unreachable!("no call is written")
    }
}

fn check(w: &World, name: &'static str, ty: &T, clauses: &[(&[T], T)]) -> (Made, Vec<String>) {
    w.run(&w.function(name, ty, clauses), &NoTactics)
}

fn define(w: &mut World, name: &'static str, ty: &T, clauses: &[(&[T], T)]) {
    let (made, items) = check(w, name, ty, clauses);
    assert!(made.unsolved.is_empty() && items.iter().any(|it| it == name));
    w.keep(&[name], made);
}

/// The kind and place of the refusal. Nothing stands in the kernel for what is refused.
fn refused((made, items): (Made, Vec<String>)) -> (Kind, Place) {
    assert_eq!(items, [""; 0]);
    let no = made.stop.expect("a refusal");
    (no.kind(), no.at)
}

/// (A : Type) → A → A
fn endo() -> T {
    pi([("A", Type), ("", N("A"))], N("A"))
}

fn with_id() -> World {
    let mut w = World::new();
    let ty = pi([("{A}", Type), ("", N("A"))], N("A"));
    define(&mut w, "id", &ty, &[(&[], lam("x", N("x")))]);
    w
}

fn nat(n: usize) -> T {
    (0..n).fold(N("zero"), |t, _| app("suc", [t]))
}

fn on_nat() -> T {
    pi([("", N("Nat"))], N("Nat"))
}

fn family() -> T {
    pi([("", N("Nat"))], Type)
}

fn with_double(opaque: bool) -> World {
    let mut w = World::new();
    let nat_type = w.data("Nat", &[("zero", N("Nat")), ("suc", on_nat())]);
    let (made, items) = w.run(&nat_type, &NoTactics);
    assert_eq!(items, ["Nat"]);
    w.keep(&["Nat", "zero", "suc"], made);
    let step = app("suc", [app("suc", [app("double", [N("n")])])]);
    let clauses: [(&[T], T); 2] = [(&[nat(0)], nat(0)), (&[app("suc", [N("n")])], step)];
    w.opaque = opaque;
    define(&mut w, "double", &on_nat(), &clauses);
    w.opaque = false;
    w
}

/// (P : Nat → Type) → P a → P b, by the identity
fn transports(w: &World, a: T, b: T) -> (Made, Vec<String>) {
    let ty = pi([("P", family()), ("", app("P", [a]))], app("P", [b]));
    check(w, "same", &ty, &[(&[], lam("P p", here(N("p"))))])
}

#[test]
fn the_identity_is_admitted_and_its_row_says_how_the_implicit_place_is_found() {
    let ty = pi([("{A}", Type), ("", N("A"))], N("A"));
    let (made, items) = check(&World::new(), "id", &ty, &[(&[], lam("x", N("x")))]);
    assert_eq!((made.stop, made.signature), (None, Signature::Admitted));
    assert_eq!(items, ["id"]);
    let row = &made.rows[0];
    assert!(matches!(row.kernel, Kernel::Def(_)));
    assert_eq!(row.telescope[0].as_ref().map(|it| &*it.name), Some("A"));
    assert_eq!(row.determined[0], Some(How::ByArguments(1)));
}

#[test]
fn an_implicit_argument_is_solved_where_it_is_forced() {
    let body = lam("B y", app("id", [app("id", [N("y")])]));
    let (made, items) = check(&with_id(), "twice", &endo(), &[(&[], body)]);
    assert_eq!((made.stop, made.unsolved), (None, vec![]));
    assert_eq!(items, ["twice"]);
}

/// `sign` takes all but zero to one; `pick P n` takes a `P (sign n)` and a `P n`, in the order given.
fn with_pick(sign_first: bool) -> World {
    let mut w = with_double(false);
    let clauses: [(&[T], T); 2] = [(&[nat(0)], nat(0)), (&[app("suc", [N("n")])], nat(1))];
    define(&mut w, "sign", &on_nat(), &clauses);
    let mut wanted = [app("sign", [N("n")]), N("n")].map(|it| app("P", [it]));
    wanted.rotate_left(usize::from(!sign_first));
    let [a, b] = wanted;
    let ty = pi(
        [("P", family()), ("n", N("Nat")), ("", a), ("", b)],
        N("Nat"),
    );
    define(&mut w, "pick", &ty, &[(&[], lam("P n a b", N("n")))]);
    w
}

/// (P : Nat → Type) → P a → P b → Nat, by pick P _
fn picks(w: &World, [a, b]: [usize; 2], last: T) -> (Made, Vec<String>) {
    let [a, b] = [a, b].map(|n| ("", app("P", [nat(n)])));
    let body = lam("P a b", app("pick", [N("P"), Blank, here(N("a")), last]));
    check(
        w,
        "f",
        &pi([("P", family()), a, b], N("Nat")),
        &[(&[], body)],
    )
}

#[test]
fn a_comparison_waits_for_the_text_that_forces_its_blank() {
    for (sign_first, given) in [(true, [1, 3]), (false, [3, 1])] {
        let (made, items) = picks(&with_pick(sign_first), given, N("b"));
        assert_eq!((made.stop, made.unsolved), (None, vec![]));
        assert_eq!(items, ["f"]);
    }
    let said = picks(&with_pick(true), [1, 0], N("b"));
    assert_eq!(refused(said).0, Kind::TypeMismatch);
    let (made, items) = picks(&with_pick(true), [1, 3], Blank);
    assert_eq!((made.stop, items), (None, vec![]));
    assert!(!made.unsolved.is_empty());
}

#[test]
fn a_mismatch_is_refused_with_its_kind_and_place() {
    let ty = pi([("A", Type), ("B", Type), ("", N("A"))], N("B"));
    let said = check(
        &World::new(),
        "cast",
        &ty,
        &[(&[], lam("A B x", here(N("x"))))],
    );
    assert_eq!(refused(said), (Kind::TypeMismatch, HERE));
    let applied = lam("A x", here(app("x", [N("x")])));
    let said = check(&World::new(), "f", &endo(), &[(&[], applied)]);
    assert_eq!(refused(said).0, Kind::ExpectedFunctionType);
}

#[test]
fn a_blank_that_nothing_forces_stays_open() {
    let (made, items) = check(
        &World::new(),
        "f",
        &endo(),
        &[(&[], lam("A x", here(Blank)))],
    );
    assert_eq!((&made.stop, items), (&None, vec![]));
    let [Meta::Blank(open)] = Vec::from_iter(made.unsolved.iter().map(|it| it.open))[..] else {
        panic!("one blank: {:?}", made.unsolved)
    };
    let told = &made.told.blanks[open.0 as usize];
    assert_eq!((told.at, &told.origin), (HERE, &BlankOrigin::Written));
    assert_eq!(made.rows[0].kernel, Kernel::Unadmitted);
}

#[test]
fn a_hole_is_told_and_no_body_reaches_the_kernel() {
    let (made, items) = check(
        &World::new(),
        "f",
        &endo(),
        &[(&[], lam("A x", here(Hole)))],
    );
    assert_eq!((made.stop, items), (None, vec![]));
    assert_eq!(Vec::from_iter(made.holes.iter().map(|it| it.place)), [HERE]);
}

#[test]
fn clauses_compute_as_written() {
    let w = with_double(false);
    let (made, items) = transports(&w, app("double", [nat(2)]), nat(4));
    assert_eq!((made.stop, items), (None, vec!["same".into()]));
    let w = with_double(false);
    let said = transports(&w, app("double", [nat(2)]), nat(5));
    assert_eq!(refused(said), (Kind::TypeMismatch, HERE));
}

#[test]
fn an_abstract_definition_does_not_compute_outside() {
    let said = transports(&with_double(true), app("double", [nat(2)]), nat(4));
    assert_eq!(refused(said), (Kind::TypeMismatch, HERE));
}

#[test]
fn a_match_covers_its_cases_and_recursion_descends() {
    let w = with_double(false);
    let said = check(&w, "f", &on_nat(), &[(&[nat(0)], nat(0))]);
    assert_eq!(refused(said).0, Kind::MissingCases);
    let said = check(&w, "f", &on_nat(), &[(&[N("n")], app("f", [N("n")]))]);
    assert_eq!(refused(said).0, Kind::NotStructural);
}

#[test]
fn a_data_type_may_not_stand_left_of_an_arrow_in_its_own_fields() {
    let w = World::new();
    let field = pi([("", N("D"))], N("D"));
    let tree = w.data("D", &[("c", pi([("", field)], N("D")))]);
    let said = w.run(&tree, &NoTactics);
    assert_eq!(refused(said).0, Kind::NotStrictlyPositive);
}

#[test]
fn a_limit_of_steps_or_of_the_stack_is_no_refusal_of_the_text() {
    let at_a_limit = Kind::KernelRejected(KernelKind::ResourceLimit);
    let body = |deep| lam("B y", (0..deep).fold(N("y"), |t, _| app("id", [t])));
    let mut w = with_id();
    w.mode.steps = 5;
    let said = check(&w, "f", &endo(), &[(&[], body(1))]);
    assert_eq!(refused(said).0, at_a_limit);
    // (the host's own walks over the text get the room that the core is denied)
    let deep = move || refused(check(&with_id(), "f", &endo(), &[(&[], body(20_000))])).0;
    let thread = std::thread::Builder::new().stack_size(1 << 28).spawn(deep);
    let said = thread.expect("a thread").join().expect("no panic");
    assert_eq!(said, at_a_limit);
}
