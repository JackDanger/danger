// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fixture::{Fixture, Outcome, site};
use body::{Coroutine, Home, Operand, Place, Rvalue, Statement, Step, Variable};
use known::Source;
use types::Head;

const NESTED: u32 = 100_000;

const STEPS: u32 = 1_000_000;

/// With one variable, and its place.
fn with_variable(home: Home) -> (Fixture, Variable, Place) {
    let mut it = Fixture::new();
    let word = it.word();
    let x = it.declare(word, home);
    let place = it.builder.place_of(x);
    (it, x, place)
}

fn scope_that_lists(count: usize) -> Outcome {
    let (mut it, x, place) = with_variable(Home::InLocal);
    it.builder.flag(place);
    it.builder.begin_scope(site());
    it.builder.end_scope(&vec![x; count]);
    it.lower(0)
}

#[test]
fn a_variable_that_is_listed_twice_is_refused() {
    assert!(scope_that_lists(1) == Outcome::Lowered);
    assert!(scope_that_lists(2) == Outcome::Refused);
}

/// Of an array in memory.
fn flag_on(step: Step) -> Outcome {
    let (mut it, _, _) = with_variable(Home::InLocal);
    let (word, two) = (it.word(), it.ty(Head::Number(2), &[]));
    let words = it.ty(Head::Array, &[word, two]);
    let array = it.declare(words, Home::OnStack);

    let whole = it.builder.place_of(array);
    let part = it.builder.step(whole, step, word);
    it.builder.flag(part);
    it.builder.begin_scope(site());
    it.builder.end_scope(&[array]);
    it.lower(1)
}

#[test]
fn a_flagged_element_is_refused() {
    assert!(flag_on(Step::Field(0)) == Outcome::Lowered);
    assert!(flag_on(Step::Element(Variable::from_index(0))) == Outcome::Refused);
}

#[test]
fn deeply_nested_statements_are_lowered() {
    let (mut it, _, place) = with_variable(Home::OnStack);
    for _ in 0..NESTED {
        it.builder.begin_scope(site());
        it.builder.begin_loop(site());
        it.builder.begin_switch(site(), place, &[0]);
    }
    let word = it.word();
    for _ in 0..NESTED {
        it.builder.begin_otherwise();
        it.builder.end();
        it.builder.end();
        let own = it.declare(word, Home::OnStack);
        it.builder.end_scope(&[own]);
    }
    assert!(it.lower(1) == Outcome::Lowered);
}

#[test]
fn a_place_with_many_steps_is_lowered() {
    let (mut it, x, _) = with_variable(Home::InLocal);
    let word = it.word();
    let single = it.ty(Head::Tuple, &[word]);
    let outer = it.declare(single, Home::OnStack);

    let mut place = it.builder.place_of(outer);
    for _ in 0..STEPS {
        place = it.builder.step(place, Step::Field(0), single);
    }
    place = it.builder.step(place, Step::Field(0), word);
    it.builder
        .push(site(), Statement::Write(place, Operand::Copy(x)));
    assert!(it.lower(2) == Outcome::Lowered);
}

// Coroutines

fn linear(it: &mut Fixture, parameter_count: u32) -> Coroutine {
    let id = it.add_type("frame", None);
    let frame = it.ty(Head::Named(id), &[]);
    it.finish_linear(parameter_count, frame)
}

fn cancel_with(takes_address: bool) -> Outcome {
    let (mut it, x, place) = with_variable(Home::InLocal);
    let value = if takes_address {
        Rvalue::Address(place)
    } else {
        Rvalue::Read(place)
    };
    it.builder.push(site(), Statement::Unreachable);
    it.builder.begin_cancel();
    it.builder.push(site(), Statement::Assign(x, value));

    let coroutine = linear(&mut it, 1);
    it.lower_source(Source::Coroutine(&coroutine))
}

#[test]
fn a_linear_coroutines_canceling_is_tested() {
    assert!(cancel_with(false) == Outcome::Lowered);
    assert!(cancel_with(true) == Outcome::Refused);
}
