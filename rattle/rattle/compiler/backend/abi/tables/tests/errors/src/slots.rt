// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where each request goes, and that the untrusted parts of a recipe's writer pass its checks.

use base::ItemId;
use mir::{GenericArg, Generics, List, Operand, Term, Ty};
use recipes::{Error, Slots, copy_recipe, function_recipe, scope_id, scope_recipe};

fn generics<'a>(parameter_count: u32, terms: &'a [Term<'a>]) -> Generics<'a> {
    Generics {
        parameter_count,
        terms: List::new(terms),
    }
}

fn started(generics: &Generics<'_>) -> Slots {
    let mut slots = Slots::new();
    assert!(slots.start(generics).is_ok());
    slots
}

#[test]
fn a_refused_call_takes_no_slot() {
    let (id, known) = (ItemId::root("f"), GenericArg::Known(0));
    let mut slots = started(&generics(1, &[]));

    let refused = slots.callee(id, List::new(&[GenericArg::FromTable(Operand::Copy(0))]));
    assert!(matches!(refused, Err(Error::TableArgument)));
    assert_eq!(slots.callee(id, List::new(&[known])).ok(), Some(-16));
    assert_eq!(slots.vtable(0).ok(), Some(-24));
    assert_eq!(slots.callee(id, List::new(&[known])).ok(), Some(-16));
}

#[test]
fn an_offset_is_never_in_the_first_slot() {
    let own = generics(1, &[]);
    let mut slots = started(&own);

    assert_eq!(slots.offset(0, &[(0, 0)]).ok(), Some(-24));
    assert!(
        function_recipe(
            ItemId::root("f"),
            &own,
            &slots,
            true,
            &[],
            &mut recipes::Scratch::new()
        )
        .is_ok()
    );
}

#[test]
fn terms_with_no_step_of_their_own_get_slots() {
    let terms = [
        Term::Type(Ty::Term(0)),
        Term::Type(Ty::Bool),
        Term::MaybeUninit(Ty::Term(0)),
        Term::Type(Ty::Term(3)),
    ];
    let own = generics(1, &terms);
    let mut slots = started(&own);

    for term in 0..5u32 {
        assert!(slots.term(term).is_ok());
    }
    assert!(
        function_recipe(
            ItemId::root("f"),
            &own,
            &slots,
            true,
            &[],
            &mut recipes::Scratch::new()
        )
        .is_ok()
    );
}

#[test]
fn a_slot_names_a_term_that_the_function_lacks() {
    let own = generics(1, &[]);
    let mut slots = started(&own);
    assert!(slots.local(1).is_ok());

    let found = function_recipe(
        ItemId::root("f"),
        &own,
        &slots,
        true,
        &[],
        &mut recipes::Scratch::new(),
    );
    assert!(matches!(found, Err(Error::TermOutOfScope)));
}

#[test]
fn a_scope_reads_the_terms_of_all_that_is_around_it() {
    let (id, own) = (ItemId::root("f"), generics(1, &[]));
    let (mut slots, mut outer, mut inner) = (started(&own), Slots::new(), Slots::new());

    assert!(
        outer
            .start_scope(&slots, scope_id(id, 0), List::new(&[Term::Part(1, 0)]))
            .is_ok()
    );
    assert!(
        inner
            .start_scope(&outer, scope_id(id, 1), List::new(&[Term::Part(3, 0)]))
            .is_ok()
    );
    for term in 0..5u32 {
        assert!(inner.term(term).is_ok());
    }

    slots.add_scope(inner);
    slots.add_scope(outer);
    assert!(scope_recipe(&own, &slots, 0).is_ok());
    assert!(scope_recipe(&own, &slots, 1).is_ok());
}

#[test]
fn a_copy_needs_one_global() {
    let (callee, copy) = (ItemId::root("f"), ItemId::root("copy"));
    let (terms, arguments) = ([Term::MaybeUninit(Ty::Bool)], [GenericArg::Known(0)]);

    let found = copy_recipe(&generics(0, &terms), callee, List::new(&arguments), copy);
    assert!(matches!(&found, Ok(written) if written.globals == 1));
}
