// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use expecting::{ExpectInInference, ExpectInInterner};
use types::{
    Access, Goal, Head, Inference, IntTy, Interner, Items, Lifetime, Scalar, Topic, Ty, UnknownKind,
};

const BOOL: Head = Head::Scalar(Scalar::Bool);

fn pair(inference: &mut Inference, first: Ty, second: Ty) -> Ty {
    inference.make(Head::Tuple, &[], &[first, second])
}

#[test]
fn unknowns_are_found_through_each_other() {
    let mut inference = Inference::new();
    let (x, y) = (
        inference.fresh(UnknownKind::Any),
        inference.fresh(UnknownKind::Any),
    );
    let boolean = inference.leaf(BOOL);
    let (left, right) = (pair(&mut inference, x, y), pair(&mut inference, y, boolean));

    assert!(inference.unify(left, right));
    assert_eq!(inference.head(x), BOOL);
    assert!(inference.is_settled());
}

#[test]
fn a_type_cannot_contain_itself() {
    let mut inference = Inference::new();
    let (x, y) = (
        inference.fresh(UnknownKind::Any),
        inference.fresh(UnknownKind::Any),
    );
    let (of_x, of_y) = (pair(&mut inference, x, x), pair(&mut inference, y, y));

    assert!(!inference.unify(x, of_x));
    assert!(inference.unify(x, of_y));
    assert!(!inference.unify(y, of_x));
}

#[test]
fn a_deep_type_needs_no_deep_stack() {
    let mut written = Interner::new(1);
    let parameter = Ty::from_index(0);
    let mut deep = parameter;
    for _ in 0..1_000_000 {
        deep = written.intern(Head::Tuple, &[], &[deep, parameter]);
    }

    let (table, mut inference) = (written.finish(), Inference::new());
    let (x, boolean) = (inference.fresh(UnknownKind::Any), inference.leaf(BOOL));
    let left = inference.instantiate(&table, deep, &[x], &mut Vec::new());
    let right = inference.instantiate(&table, deep, &[boolean], &mut Vec::new());

    assert!(inference.has_unknown(left));
    assert!(!inference.unify(x, left));
    assert!(inference.may_unify(left, right));
    assert!(inference.unify(left, right));
    assert!(!inference.has_unknown(left));
}

#[test]
fn an_integer_stays_one_after_a_mismatch_and_defaults_to_i32() {
    let mut inference = Inference::new();
    let any = inference.fresh(UnknownKind::Any);
    let (integer, float) = (
        inference.fresh(UnknownKind::Integer),
        inference.fresh(UnknownKind::Float),
    );
    let boolean = inference.leaf(BOOL);

    assert!(inference.unify(any, integer));
    assert!(!inference.unify(any, boolean));
    assert!(!inference.unify(any, float));
    assert_eq!(inference.unknown_kind(any), Some(UnknownKind::Integer));

    inference.default_numbers();
    assert_eq!(inference.head(any), Head::Scalar(Scalar::Int(IntTy::I32)));
}

#[test]
fn an_error_is_equal_to_anything() {
    let mut inference = Inference::new();
    let (error, boolean) = (inference.leaf(Head::Error), inference.leaf(BOOL));
    let integer = inference.fresh(UnknownKind::Integer);

    assert!(inference.unify(error, boolean));
    assert!(inference.unify(integer, error));
}

#[test]
fn instantiating_erases_lifetimes_and_leaves_projections_to_the_solver() {
    let mut interner = Interner::new(1);
    let projection = interner.intern(Head::Part(1), &[], &[Ty::from_index(0)]);
    let declared = interner.intern(
        Head::Reference(Access::Shared),
        &[Lifetime::Static],
        &[projection],
    );

    let mut inference = Inference::new();
    let witness = inference.fresh(UnknownKind::Any);
    let mut goals = Vec::new();
    let instance = inference.instantiate(interner.table(), declared, &[witness], &mut goals);

    let pointee = inference.child(instance, 0);
    assert!(matches!(
        inference.lifetimes(instance),
        [Lifetime::Inferred]
    ));
    assert!(matches!(goals.as_slice(), [Goal::Part { index: 1, ty, .. }] if *ty == pointee));
}

#[test]
fn rewinding_forgets_a_cached_scalar() {
    let mut inference = Inference::new();
    let checkpoint = inference.checkpoint();
    inference.leaf(BOOL);
    inference.rewind(checkpoint);

    inference.leaf(Head::Never);
    let boolean = inference.leaf(BOOL);
    assert_eq!(inference.head(boolean), BOOL);
}

#[test]
fn a_type_that_keeps_doubling_is_too_large() {
    let mut inference = Inference::new();
    let mut ty = inference.leaf(BOOL);
    assert!(!inference.is_too_large(ty, Items::new().limits()));

    for _ in 0..64 {
        ty = pair(&mut inference, ty, ty);
    }
    assert!(inference.is_too_large(ty, Items::new().limits()));
}

#[test]
fn rewinding_unsets_an_older_unknown() {
    let mut inference = Inference::new();
    let unknown = inference.fresh(UnknownKind::Any);
    let checkpoint = inference.checkpoint();

    let never = inference.leaf(Head::Never);
    assert!(inference.unify(unknown, never));
    inference.rewind(checkpoint);
    assert_eq!(inference.unknown_kind(unknown), Some(UnknownKind::Any));
}

#[test]
fn a_rewind_forgets_answers_that_rest_on_an_unset_unknown() {
    let mut inference = Inference::new();
    let unknown = inference.fresh(UnknownKind::Any);
    let about = inference.make(Head::Tuple, &[], &[unknown]);
    let asker = Some(inference.inner.new_asker());

    let checkpoint = inference.inner.checkpoint();
    let value = inference.make(Head::Tuple, &[], &[]);
    assert!(inference.unify(unknown, value));
    let question = inference
        .inner
        .question(asker, Topic::Part(0), about)
        .expect("it has no unknown");
    inference.inner.remember(question, about);
    assert!(inference.inner.is_answered(question));

    inference.inner.rewind(checkpoint);
    assert!(!inference.inner.is_answered(question));
}
