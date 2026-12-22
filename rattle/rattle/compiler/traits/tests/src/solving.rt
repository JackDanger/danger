// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the solver infers.

use crate::fixture::{app, in_app};
use expecting::{ExpectInInference, ExpectInItems};
use traits::{Implements, Impls, Progress, Solver};
use types::{Access, Goal, Head, Inference, IntTy, Items, Scalar, UnknownKind};

const BOOL: Head = Head::Scalar(Scalar::Bool);

/// Solves the bounds of `callee` inside `caller`, with an unknown of this class for its first
/// parameter. It gives the head that the unknown gets, unless a goal is stuck.
fn inferred(text: &str, class: UnknownKind) -> Option<Head> {
    let definitions = app(text);
    let items = definitions.items();
    let impls = Impls::new(items);
    let mut inference = Inference::new();

    let callee = items.get(in_app("callee"));
    let mut arguments = inference.fresh_arguments(callee).as_slice().to_vec();
    let unknown = inference.fresh(class);
    *arguments.first_mut().expect("the callee is generic") = unknown;

    let mut goals = Vec::new();
    inference.require_bounds(callee, &arguments, &mut goals);
    let mut stuck = Vec::new();
    for &goal in &goals {
        match solve(items, &impls, &mut inference, goal, &mut stuck) {
            Progress::Solved => {}
            Progress::Stuck => return None,
            Progress::Failed | Progress::GaveUp => panic!("a bound fails"),
        }
    }
    if stuck.is_empty() {
        Some(inference.head(unknown))
    } else {
        None
    }
}

#[test]
fn a_sole_impl_decides_only_numbers() {
    let text = "
        trait Index<I> {} struct List; impl Index<usize> for List {}
        fn callee<I>() where List: Index<I> {} fn caller() {}
    ";
    assert_eq!(inferred(text, UnknownKind::Any), None);
    assert_eq!(
        inferred(text, UnknownKind::Integer),
        Some(Head::Scalar(Scalar::Int(IntTy::Usize)))
    );
    assert_eq!(
        inferred(
            &format!("{text} impl Index<u8> for List {{}}"),
            UnknownKind::Integer
        ),
        None
    );
}

#[test]
fn an_associated_type_comes_through_impls() {
    let text = "
        trait Source { type Item; }
        impl Source for u8 { type Item = bool; }
        impl<S: Source> Source for Box<S> { type Item = S::Item; }
        fn callee<I>() where Box<Box<u8>>: Source<Item = I> {} fn caller() {}
    ";
    assert_eq!(inferred(text, UnknownKind::Any), Some(BOOL));
}

#[test]
fn an_assumption_decides_arguments_and_associated_types() {
    let items =
        "trait Map<A> { type Out; } trait Sub: Map<bool, Out = bool> {} struct S; fn caller() where S: Sub {}";
    assert_eq!(
        inferred(
            &format!("{items} fn callee<A>() where S: Map<A> {{}}"),
            UnknownKind::Any
        ),
        Some(BOOL)
    );
    assert_eq!(
        inferred(
            &format!("{items} fn callee<O>() where S: Map<bool, Out = O> {{}}"),
            UnknownKind::Any
        ),
        Some(BOOL)
    );
}

#[test]
fn probing_heeds_bounds_and_changes_nothing() {
    let definitions = app(
        "trait A {} impl<T: Copy> A for (T,) {} trait B {} impl B for (u8,) {} fn caller() {}",
    );
    let impls = Impls::new(definitions.items());
    let mut inference = Inference::new();

    let number = inference.fresh(UnknownKind::Integer);
    let unique = inference.reference(Access::Unique, number);
    let of_number = inference.make(Head::Tuple, &[], &[number]);
    let of_unique = inference.make(Head::Tuple, &[], &[unique]);
    let count = inference.count();

    assert_eq!(
        probe(
            definitions.items(),
            &impls,
            &mut inference,
            in_app("A"),
            of_number
        ),
        Implements::Maybe
    );
    assert_eq!(
        probe(
            definitions.items(),
            &impls,
            &mut inference,
            in_app("B"),
            of_number
        ),
        Implements::Maybe
    );
    assert_eq!(
        probe(
            definitions.items(),
            &impls,
            &mut inference,
            in_app("A"),
            of_unique
        ),
        Implements::No
    );
    assert_eq!(
        (inference.count(), inference.unknown_kind(number)),
        (count, Some(UnknownKind::Integer))
    );
}

/// Probes `A` for a tuple that is nested this deeply.
fn probe_nested(text: &str, depth: u32) -> Implements {
    let definitions = app(text);
    let impls = Impls::new(definitions.items());
    let mut inference = Inference::new();
    let mut ty = inference.leaf(BOOL);
    for _ in 0..depth {
        ty = inference.make(Head::Tuple, &[], &[ty]);
    }
    probe(definitions.items(), &impls, &mut inference, in_app("A"), ty)
}

#[test]
fn a_remembered_witness_costs_nothing() {
    let text = "
        trait A {} impl A for bool {} impl<T: A + B> A for (T,) {}
        trait B {} impl B for bool {} impl<T: A + B> B for (T,) {}
        fn caller() {}
    ";
    assert_eq!(probe_nested(text, 40), Implements::Maybe);
}

fn probe(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    trait_id: base::ItemId,
    ty: types::Ty,
) -> Implements {
    assert!(items.knows_table(inference.inner.table()));
    let Some(solver) = Solver::new(items, impls, inference, in_app("caller")) else {
        panic!("the items are closed");
    };
    assert!(inference.inner.table().has(ty));
    assert!(items.is_closed());
    assert!(items.knows_head(Head::BuiltIn(trait_id)));
    solver.proved().probe(&mut inference.inner, trait_id, ty)
}

fn solve(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    goal: Goal,
    stuck: &mut Vec<Goal>,
) -> Progress {
    assert!(items.knows_table(inference.inner.table()));
    let Some(solver) = Solver::new(items, impls, inference, in_app("caller")) else {
        panic!("the items are closed");
    };
    let (Goal::Holds {
        bound: given,
        witness: sought,
    }
    | Goal::Part {
        witness: given,
        ty: sought,
        ..
    }) = goal;
    assert!(inference.inner.table().has(given));
    assert!(inference.inner.table().has(sought));
    solver.proved().solve(&mut inference.inner, goal, stuck)
}
