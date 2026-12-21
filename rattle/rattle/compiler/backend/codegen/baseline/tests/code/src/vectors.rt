// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Declaration, Entry, Function, Generics, Impl, IntTy, List, Operand, Statement, Term,
    TermBuf, Ty, VectorOp,
};
use object::{Code, Runtime, Symbol};
use x64_backend::{Scratch, Signatures};

fn count_overflows(code: &Code) -> usize {
    let mut count: usize = 0;
    for relocation in code.relocations() {
        if let Symbol::Runtime(Runtime::Overflow) = relocation.target() {
            count = count.saturating_add(1);
        }
    }
    count
}

pub fn lay_out<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Option<Layouts<'a>> {
    Layouts::new(generics, &mut items).ok()
}

fn check_compiled<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<usize> {
    let (id, mut scratch) = (ItemId::root("f"), Scratch::new());
    match x64_backend::compile(id, function, layouts, signatures, false, &mut scratch) {
        Ok(compiled) => Some(count_overflows(&compiled.code)),
        Err(_) => None,
    }
}

fn check_function<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> Option<usize> {
    let layouts = lay_out(&function.generics, items)?;
    check_compiled(function, &layouts, signatures)
}

/// How many places can overflow, in a function whose one local is a vector of bytes.
fn stack_checks(lanes: u32, body: &BodyBuf, signatures: &Signatures<'_>) -> Option<usize> {
    let mut terms = TermBuf::new();
    let variables = [Ty::Term(terms.push(&Term::FixedSimd(Ty::Int(IntTy::U8), lanes)))];
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    };

    let items = ItemMap::new(CompilationConfig::default());
    check_function(&function, &items, signatures)
}

fn shuffle_adds_no_check(lanes: u32) -> bool {
    let (mut body, none) = (BodyBuf::new(), Signatures::new());
    body.push(&Statement::Vector(0, VectorOp::LaneIndices));
    let before = stack_checks(lanes, &body, &none);

    let itself = Operand::Copy(0);
    body.push(&Statement::Vector(0, VectorOp::ShuffleBy(itself, itself, itself)));
    before.is_some() && stack_checks(lanes, &body, &none) == before
}

#[test]
fn a_shuffle_cannot_overflow_the_stack() {
    assert!(shuffle_adds_no_check(16));

    // This one is too large for the fixed part of a frame.
    assert!(shuffle_adds_no_check(1 << 25));
}

/// An impl whose one associated type is a vector.
fn with_vector_part(id: ItemId) -> ItemMap {
    let mut terms = TermBuf::new();
    let parts = [terms.push(&Term::FixedSimd(Ty::Int(IntTy::U32), 4))];
    let declaration = Declaration::Impl(Impl {
        trait_id: ItemId::root("Trait"),
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parts: List::new(&parts),
        constants: List::empty(),
        methods: List::empty(),
    });

    let mut items = ItemMap::new(CompilationConfig::default());
    items.insert(id, &declaration);
    items
}

fn is_proved<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> bool {
    let (id, mut scratch) = (ItemId::root("f"), Scratch::new());
    x64_backend::compile(id, function, layouts, signatures, true, &mut scratch).is_ok()
}

fn has_proof<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> bool {
    match lay_out(&function.generics, items) {
        Some(layouts) => is_proved(function, &layouts, signatures),
        None => false,
    }
}

fn counts_lanes_of_part(signatures: &Signatures<'_>) -> bool {
    let id = ItemId::root("impl");
    let mut terms = TermBuf::new();
    let witness = terms.push(&Term::Impl(id, List::empty()));
    let variables = [Ty::Term(terms.push(&Term::Part(witness, 0)))];

    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(0, VectorOp::LaneIndices));
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    };

    let items = with_vector_part(id);
    has_proof(&function, &items, signatures)
}

#[test]
fn an_associated_type_can_be_a_vector() {
    assert!(counts_lanes_of_part(&Signatures::new()));
}
