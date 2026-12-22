// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the table routines read stays. Each recipe has the relocations that a backend writes.

use crate::objects::{calls, code, id, kept, leaf, object_of};
use base::Name;
use layout::Layouts;
use mir::{Generics, Impl, List, Method, Repr, Term, TermBuf, Ty, TypeDefinition};
use object::{Contents, Declaration, Definition, Symbol};
use recipes::{Slots, Written};

fn recipe(name: &str, references: Written) -> Definition {
    Definition::new(
        Declaration::new(Symbol::Recipe(id(name)), Name::new(name), Vec::new()),
        Contents::Code(references.code),
    )
}

fn empty_recipe(name: &str) -> Definition {
    code(Symbol::Recipe(id(name)), name, None)
}

fn only(term: Term<'_>) -> TermBuf {
    let mut terms = TermBuf::new();
    terms.push(&term);
    terms
}

fn generic(terms: &TermBuf) -> Generics<'_> {
    Generics {
        parameter_count: 1,
        terms: terms.as_list(),
    }
}

/// The names that stay if `main` refers to the first of these.
fn kept_from(first: Definition, second: Definition, third: Definition) -> String {
    let main = calls("main", first.symbol());
    kept(vec![object_of(vec![
        main,
        first,
        second,
        third,
        leaf("unused")
    ])])
}

#[test]
fn a_type_keeps_the_types_of_its_fields() {
    let terms = only(Term::Named(id("Field"), List::empty()));
    let references = recipes::type_recipe(
        &TypeDefinition {
            generics: generic(&terms),
            variants: List::new(&[List::new(&[Ty::Term(1)])]),
            repr: Repr::default(),
            hides_niche: false,
        },
        &Layouts::with_capacity(0),
        &mut recipes::Scratch::new(),
    )
    .expect("the type has a recipe");
    let names = kept_from(
        recipe("Type", references),
        empty_recipe("Field"),
        empty_recipe("Other"),
    );
    assert_eq!(names, "main Type Field |");
}

#[test]
fn an_impl_keeps_its_parts_and_methods() {
    let terms = only(Term::Impl(id("part"), List::empty()));
    let references = recipes::impl_recipe(
        &Impl {
            trait_id: id("Trait"),
            generics: generic(&terms),
            parts: List::new(&[1]),
            constants: List::empty(),
            methods: List::new(&[Method {
                function: id("method"),
                arguments: List::empty(),
            }]),
        },
        &mut recipes::Scratch::new(),
    )
    .expect("the impl has a recipe");
    let names = kept_from(
        recipe("impl", references),
        empty_recipe("part"),
        leaf("method"),
    );
    assert_eq!(names, "main impl part method |");
}

#[test]
fn a_function_keeps_the_types_of_its_locals() {
    let terms = only(Term::Named(id("Local"), List::empty()));
    let mut slots = Slots::new();
    slots.start(&generic(&terms)).expect("it has few terms");
    slots.local(1).expect("the term has a slot");

    let references = recipes::function_recipe(
        id("f"),
        &generic(&terms),
        &slots,
        false,
        &[],
        &mut recipes::Scratch::new(),
    )
    .expect("the function has a recipe");
    let names = kept_from(recipe("f", references), leaf("f"), empty_recipe("Local"));
    assert_eq!(names, "main f f Local |");
}
