// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A de Bruijn index is a `u32`, and `Ix`'s field is public, so a Rust caller can write the largest
//! one. If a sum that passes it wrapped, `shift(Var(u32::MAX), 0, 1)` would be
//! `Var(0)`, which is not the term meant, and a door that refuses the first admits the second.
//! Such a sum is refused in words, in every
//! build.

use crate::judged::judged;
use antt_text::print;

use antt_terms::data::{ConSig, DataSig, Face, FieldSig, SortSig, rescope};
use antt_terms::level::Level;
use antt_terms::syntax::{Block, Ix, Terms, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
use print::occurs;
use std::panic::{AssertUnwindSafe, catch_unwind};

const LAST: u32 = u32::MAX;

fn var(ts: &Terms, i: u32) -> TmId {
    ts.add(Tm::Var(Ix(i)))
}

fn lam(ts: &Terms, body: TmId) -> TmId {
    ts.add(Tm::Lam(ts.name("x"), body))
}

/// The words with which `call` is refused.
fn refusal<T>(call: impl FnOnce(&Terms) -> T) -> String {
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Err(panic) = catch_unwind(AssertUnwindSafe(|| call(g.terms()))) else {
        return String::from("(it was not refused)");
    };
    let words = panic.downcast_ref::<String>().cloned();
    words.unwrap_or_else(|| (*panic.downcast_ref::<&str>().expect("a message")).into())
}

const PAST_THE_LAST: &str = "the largest index, depth or place there is";
const NO_SUCH_PLACE: &str = "that a de Bruijn index can name";

fn type0(ts: &Terms) -> TmId {
    ts.add(Tm::Type(ts.level(Level::constant(0))))
}

/// `id : (A : Type 0) → A → A` with the body `λ A. inner`, at the checked door.
fn id_with(g: &mut Globals, inner: impl FnOnce(&Terms) -> TmId) -> Result<(), ErrorKind> {
    let ts = g.terms();
    let to_a = ts.add(Tm::Pi(ts.name("x"), var(ts, 0), var(ts, 1)));
    let ty = ts.add(Tm::Pi(ts.name("A"), type0(ts), to_a));
    let body = lam(ts, inner(ts));
    let said = g.add_definition("id", &[], ty, body);
    said.map(|_| ()).map_err(|e| e.kind)
}

#[test]
fn an_index_raised_past_the_last_is_refused() {
    for (i, by) in [(LAST, 1), (LAST - 1, 5), (7, LAST)] {
        let words = refusal(|ts| ts.shift(var(ts, i), 0, by));
        assert!(words.contains(PAST_THE_LAST), "{i} by {by}: {words}");
    }
}

/// Under a binder the cutoff is one more. Wrapped to 0, it let the BOUND variable be raised.
#[test]
fn a_cutoff_raised_past_the_last_is_refused() {
    let words = refusal(|ts| ts.shift(lam(ts, var(ts, 0)), LAST, 1));
    assert!(words.contains(PAST_THE_LAST), "{words}");
}

#[test]
fn what_fits_is_shifted_as_before() {
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let ts = g.terms();
    assert_eq!(ts.get(ts.shift(var(ts, LAST - 1), 0, 1)), Tm::Var(Ix(LAST)));
    assert_eq!(ts.get(ts.shift(var(ts, 0), 0, LAST)), Tm::Var(Ix(LAST)));
    // (below the cutoff nothing is added, however much is asked for)
    assert_eq!(ts.get(ts.shift(var(ts, 3), 4, LAST)), Tm::Var(Ix(3)));
    // (the largest cutoff that a binder can still be entered under: the bound variable stays)
    let Tm::Lam(_, body) = ts.get(ts.shift(lam(ts, var(ts, 0)), LAST - 1, 1)) else {
        panic!("a λ is shifted to a λ")
    };
    assert_eq!(ts.get(body), Tm::Var(Ix(0)));
}

/// The spelling of a path type weakens its endpoints under a binder.
#[test]
fn the_path_spelling_refuses_an_endpoint_at_the_last_index() {
    let words = refusal(|ts| ts.pathp(ts.name("i"), var(ts, 0), var(ts, LAST), var(ts, 0)));
    assert!(words.contains(PAST_THE_LAST), "pathp: {words}");
}

/// `Block`'s fields are public too. One that ends before it starts holds nothing, and not
/// 2³² − 1 nodes.
#[test]
fn a_block_that_ends_before_it_starts_is_empty() {
    let backward = Block { start: 1, end: 0 };
    assert_eq!((backward.len(), backward.is_empty()), (0, true));
}

/// `rescope` sends the variable at a level of one context to a level of another, and both are the
/// caller's numbers. A level that the target context does not have must not come out as another
/// variable: with `map [1]` into a context of one, the FREE variable of `λ. Var(1)` would become the
/// bound one, and the door would take as `λ A x. x` what it refuses under the honest map.
#[test]
fn rescope_refuses_a_place_that_a_context_does_not_have() {
    let free_under_a_binder = |ts: &Terms| lam(ts, var(ts, 1));
    let beyond = 1usize << 32;
    type Call = (&'static str, fn(&Terms) -> TmId, [usize; 1], usize);
    let calls: [Call; 4] = [
        ("a level past the target", free_under_a_binder, [1], 1),
        ("the same, no binder", |ts| var(ts, 0), [1], 1),
        (
            "a target too deep for an index",
            |ts| var(ts, 0),
            [0],
            beyond + 1,
        ),
        ("a variable past the source", |ts| var(ts, 5), [0], 1),
    ];
    for (what, term, map, dst) in calls {
        let words = refusal(|ts| rescope(ts, term(ts), 1, &map, dst));
        assert!(words.contains(NO_SUCH_PLACE), "{what}: {words}");
    }
    // (the last index there is, and then one binder more)
    let words = refusal(|ts| rescope(ts, free_under_a_binder(ts), 1, &[0], beyond));
    assert!(words.contains(PAST_THE_LAST), "{words}");

    let honest = |ts: &Terms| rescope(ts, free_under_a_binder(ts), 1, &[0], 1);
    assert_eq!(
        id_with(
            &mut judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            honest
        ),
        Err(ErrorKind::TypeMismatch)
    );
}

/// What walks a term with a count of the binders entered takes the count it starts from from its
/// caller. Wrapped to 0 under the first binder, it took the bound variable for the one asked about.
#[test]
fn a_count_of_binders_raised_past_the_last_is_refused() {
    let words = refusal(|ts| occurs(ts, lam(ts, var(ts, 0)), LAST));
    assert!(words.contains(PAST_THE_LAST), "occurs: {words}");
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    assert!(!occurs(g.terms(), lam(g.terms(), var(g.terms(), 0)), 0));
    assert!(occurs(g.terms(), lam(g.terms(), var(g.terms(), 1)), 0));
}

/// A face's fields are public, and so is the number of dimensions that it is written over.
#[test]
fn a_face_refuses_a_dimension_that_the_constructor_does_not_have() {
    let at_0 = |dim| Face::End { dim, end: false };
    for (dim, dims) in [(5, 2), (0, (1usize << 32) + 1)] {
        let words = refusal(|ts| at_0(dim).cof_tm(ts, dims));
        assert!(words.contains(NO_SUCH_PLACE), "{dim} of {dims}: {words}");
    }
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let Tm::CofEq(i, _) = g.terms().get(at_0(0).cof_tm(g.terms(), 2)) else {
        panic!("a face is an equation")
    };
    assert_eq!(g.terms().get(i), Tm::Var(Ix(1)));
}

/// Every refusal ends "the session can be used as before". One session meets each kind in turn, the
/// first after it has built part of its answer, and then admits a definition.
#[test]
fn after_each_refusal_the_session_admits_as_before() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    type Call = (&'static str, fn(&Terms));
    let calls: [Call; 4] = [
        ("shift", |ts| {
            ts.shift(ts.add(Tm::App(var(ts, 0), var(ts, LAST))), 0, 1);
        }),
        ("rescope", |ts| {
            rescope(ts, ts.add(Tm::App(var(ts, 0), var(ts, 5))), 1, &[0], 1);
        }),
        ("occurs", |ts| {
            occurs(ts, lam(ts, var(ts, 0)), LAST);
        }),
        ("cof_tm", |ts| {
            Face::End { dim: 5, end: false }.cof_tm(ts, 2);
        }),
    ];
    for (what, call) in calls {
        let refused = catch_unwind(AssertUnwindSafe(|| call(g.terms())));
        assert!(refused.is_err(), "{what}");
    }
    assert_eq!(id_with(&mut g, |ts| lam(ts, var(ts, 0))), Ok(()));
}

/// The data door's derivations add to indices too. No index of a caller's reaches them: the door
/// holds every term of a signature to its context first, and refuses as for any unbound variable.
#[test]
fn the_data_door_refuses_the_last_indices_before_it_derives() {
    for i in [LAST, LAST - 1] {
        for under_a_binder in [false, true] {
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let ts = g.terms();
            let ty = if under_a_binder {
                lam(ts, var(ts, i))
            } else {
                var(ts, i)
            };
            let sig = DataSig {
                level_names: vec![],
                level: Level::constant(0),
                params: vec![],
                sorts: vec![SortSig {
                    name: "D".into(),
                    indices: vec![],
                }],
                cons: vec![ConSig {
                    name: "c".into(),
                    fields: vec![FieldSig::Ext {
                        name: "a".into(),
                        ty,
                    }],
                    sort: 0,
                    target_indices: vec![],
                    dims: vec![],
                    boundary: vec![],
                }],
            };
            let said = g.add_data(&sig).map(|_| ()).map_err(|e| e.kind);
            assert_eq!(
                said,
                Err(ErrorKind::UnboundVariable),
                "{i}, {under_a_binder}"
            );
        }
    }
}
