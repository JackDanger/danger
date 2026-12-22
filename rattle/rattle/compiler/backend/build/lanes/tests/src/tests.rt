// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use codegen::{Named, Unit};
use lanes::parts_of;
use mir::Operand::Constant;
use mir::{BodyBuf, Entry, Function, Generics, IntTy, List, PackedFunction, Rvalue, Statement, Ty};

const WORD: Ty = Ty::Int(IntTy::U64);

fn function(statements: u64) -> PackedFunction {
    let mut body = BodyBuf::new();
    for value in 0..statements {
        body.push(&Statement::Assign(0, Rvalue::Operand(Constant(WORD, value))));
    }
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::empty(),
        result: Ty::Unit,
        variables: List::new(&[WORD]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// How many functions each part has, for functions of these many statements.
fn lengths(sizes: &[u64]) -> Vec<usize> {
    let mut functions = Vec::new();
    for &size in sizes {
        let id = ItemId::from_bits(functions.len() as u64);
        functions.push(Named::new(id, Name::new("f"), function(size)));
    }

    let mut lengths = Vec::new();
    let mut next = 0u64;
    for part in parts_of(&[Unit::new(functions, Vec::new())]) {
        for named in part.functions() {
            assert_eq!(named.id().to_bits(), next);
            next = next.wrapping_add(1);
        }
        lengths.push(part.functions().len());
    }
    lengths
}

#[test]
fn small_functions_share_a_part() {
    assert_eq!(lengths(&[1; 130]), vec![64, 64, 2]);
}

#[test]
fn large_functions_are_apart() {
    assert_eq!(lengths(&[20000; 5]), vec![1, 1, 1, 1, 1]);
}

#[test]
fn a_large_function_ends_its_part() {
    assert_eq!(lengths(&[1, 1, 20000, 1]), vec![3, 1]);
}

#[test]
fn nothing_has_no_part() {
    assert!(lengths(&[]).is_empty());
}
