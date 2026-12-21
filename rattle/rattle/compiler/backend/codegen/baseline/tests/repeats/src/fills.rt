// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, Intrinsic, List, Operand, Rvalue, Statement, Term,
    TermBuf, Ty,
};
use object::{Code, Runtime, Symbol};
use x64_backend::{Scratch, Signatures};

/// The calls of the routines that fill and that copy.
fn count_calls(code: &Code) -> (usize, usize) {
    let (mut fills, mut copies): (usize, usize) = (0, 0);
    for relocation in code.relocations() {
        match relocation.target() {
            Symbol::Runtime(Runtime::Fill) => fills = fills.saturating_add(1),
            Symbol::Runtime(Runtime::Copy) => copies = copies.saturating_add(1),
            _ => {}
        }
    }
    (fills, copies)
}

fn lay_out<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Option<Layouts<'a>> {
    Layouts::new(generics, &mut items).ok()
}

fn calls_with<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<(usize, usize)> {
    let (id, mut scratch) = (ItemId::root("f"), Scratch::new());
    match x64_backend::compile(id, function, layouts, signatures, false, &mut scratch) {
        Ok(compiled) => Some(count_calls(&compiled.code)),
        Err(_) => None,
    }
}

fn calls_in<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> Option<(usize, usize)> {
    let layouts = lay_out(&function.generics, items)?;
    calls_with(function, &layouts, signatures)
}

fn calls_to_repeat(
    element: IntTy,
    bits: u64,
    length: u64,
    signatures: &Signatures<'_>,
) -> Option<(usize, usize)> {
    let mut terms = TermBuf::new();
    let array = Ty::Term(terms.push(&Term::FixedArray(Ty::Int(element), length)));
    let (variables, operands) = ([array], [Operand::Constant(Ty::Int(element), bits)]);

    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(
        0,
        Rvalue::Intrinsic(Intrinsic::Repeat(array), List::new(&operands)),
    ));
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
    calls_in(&function, &items, signatures)
}

#[test]
fn equal_bytes_are_filled() {
    let none = Signatures::new();
    assert!(calls_to_repeat(IntTy::U8, 7, 1000, &none) == Some((1, 0)));
    assert!(calls_to_repeat(IntTy::U64, 0, 100, &none) == Some((1, 0)));
}

#[test]
fn many_elements_are_copied() {
    assert!(calls_to_repeat(IntTy::U32, 7, 100, &Signatures::new()) == Some((0, 1)));
}

#[test]
fn few_elements_are_written() {
    assert!(calls_to_repeat(IntTy::U32, 7, 16, &Signatures::new()) == Some((0, 0)));
}
