// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the code writes into the function's own area.

use super::layouts_of;
use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use machine::Width;
use mid::Inst;
use mir::{
    BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, Intrinsic, List, Operand, Place,
    Rvalue, Statement, Term, TermBuf, Ty,
};
use to_mid::lower;
use x64_backend::{Signatures, can_start};

fn lines_of(function: &Function<'_>) -> Vec<Inst> {
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = layouts_of(&function.generics, &items);
    lines_with(function, &layouts, &Signatures::new())
}

fn lines_with(
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    signatures: &Signatures<'_>,
) -> Vec<Inst> {
    assert!(can_start(function, layouts));
    let lowered = lower(ItemId::root("f"), function, layouts, signatures).expect("it is plain");
    lowered.graph.instructions
}

fn stores(lines: &[Inst], width: Width) -> usize {
    let mut count: usize = 0;
    for line in lines {
        if matches!(*line, Inst::Store { w, .. } if w == width) {
            count = count.wrapping_add(1);
        }
    }
    count
}

/// A function that hands its array on through a pointer.
fn hands_on(elements: u64) -> Vec<Inst> {
    let mut terms = TermBuf::new();
    let array = terms.push(&Term::FixedArray(Ty::Int(IntTy::U32), elements));
    let arguments = [Operand::Copy(1)];
    let mut body = BodyBuf::new();
    body.push(&Statement::Call(
        2,
        FunctionRef::Indirect(Operand::Copy(0)),
        List::new(&arguments),
    ));
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));

    let parameters = [Ty::NonNull, Ty::Term(array)];
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&parameters),
        result: Ty::Unit,
        variables: List::new(&[Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    };
    lines_of(&function)
}

#[test]
fn a_small_value_is_handed_on_in_whole_words() {
    for (elements, words) in [(1, 1), (2, 1), (3, 2), (4, 2)] {
        let lines = hands_on(elements);
        assert_eq!(stores(&lines, Width::W64), words);
        assert_eq!(stores(&lines, Width::W32), 0);
    }
}

/// The words of no value in a function that hands the address of an array on, and then lets it go.
fn words_written_over(elements: u64) -> usize {
    let mut terms = TermBuf::new();
    let array = terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), elements));
    let arguments = [Operand::Copy(1)];
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Call(
        2,
        FunctionRef::Indirect(Operand::Copy(0)),
        List::new(&arguments),
    ));
    let mut body = BodyBuf::new();
    body.push_storage(1, Ty::Term(array), &mut inner);
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));

    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&[Ty::NonNull, Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    };
    stores(&lines_of(&function), Width::W64)
}

#[test]
fn a_small_storage_is_written_over_where_it_ends() {
    assert_eq!(words_written_over(3), 3);
    assert_eq!(words_written_over(1000), 0);
}

/// The area of a function that fills or loads an array, and stores it through a pointer, or to
/// storage of its own.
fn area_for_a_stored_array(is_loaded: bool, is_own: bool) -> u32 {
    let mut terms = TermBuf::new();
    let array = terms.push(&Term::FixedArray(Ty::Int(IntTy::U8), 40_000));
    let at = |pointer| Place {
        pointer: Operand::Copy(pointer),
        ty: Ty::Term(array),
        projections: List::empty(),
    };
    let pointer_at = |pointer| Place {
        ty: Ty::RawPointer,
        ..at(pointer)
    };
    let element = [Operand::Constant(Ty::Int(IntTy::U8), 7)];
    let value = if is_loaded {
        Rvalue::Load(at(1))
    } else {
        Rvalue::Intrinsic(Intrinsic::Repeat(Ty::Term(array)), List::new(&element))
    };
    let mut body = BodyBuf::new();
    if is_own {
        let mut inner = BodyBuf::new();
        inner.push(&Statement::Assign(2, value));
        inner.push(&Statement::Store(at(3), Operand::Copy(2)));
        inner.push(&Statement::Store(pointer_at(0), Operand::Copy(3)));
        body.push_storage(3, Ty::Term(array), &mut inner);
    } else {
        body.push(&Statement::Assign(2, value));
        body.push(&Statement::Store(at(0), Operand::Copy(2)));
    }
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));

    let variables = [Ty::Term(array), Ty::RawPointer];
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::RawPointer]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    };
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = layouts_of(&function.generics, &items);
    let signatures = Signatures::new();
    assert!(can_start(&function, &layouts));
    let lowered = lower(ItemId::root("f"), &function, &layouts, &signatures);
    lowered.expect("it is plain").graph.area
}

#[test]
fn a_value_that_is_only_stored_takes_no_room() {
    assert_eq!(area_for_a_stored_array(false, false), 0);
    assert_eq!(area_for_a_stored_array(true, false), 0);
}

#[test]
fn an_array_that_is_filled_takes_its_size_once() {
    assert_eq!(area_for_a_stored_array(false, true), 40_000);
}
