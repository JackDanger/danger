// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, PackedFunction, Rvalue, Statement,
    Ty,
};
use object::Code;
use specializer::{DEFAULT_FUEL, Policy, Session, Shelf};

/// The locals after the two parameters.
const LEFT: u32 = 2;

const TEST: u32 = 3;

const RESULT: u32 = 4;

/// Mixes the second parameter into the first this many times.
fn repeated(turns: u64) -> PackedFunction {
    let word = Ty::Int(IntTy::U64);
    let (mut body, mut block, mut turn) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    let (mut leave, mut stay) = (BodyBuf::new(), BodyBuf::new());
    let binary = |op, left, right| Rvalue::Binary(op, word, left, right);
    leave.push(&Statement::Exit(1));
    let is_over = binary(BinaryOp::Eq, Copy(LEFT), Constant(word, 0));
    turn.push(&Statement::Assign(TEST, is_over));
    turn.push_cond(Copy(TEST), &mut leave, &mut stay);
    let product = binary(BinaryOp::Mul(Wrapping), Copy(RESULT), Copy(1));
    turn.push(&Statement::Assign(RESULT, product));
    let fewer = binary(BinaryOp::Sub(Wrapping), Copy(LEFT), Constant(word, 1));
    turn.push(&Statement::Assign(LEFT, fewer));
    block.push_loop(&mut turn);

    let count = Rvalue::Operand(Constant(word, turns));
    body.push(&Statement::Assign(LEFT, count));
    body.push(&Statement::Assign(RESULT, Rvalue::Operand(Copy(0))));
    body.push_block(&mut block);
    body.push(&Statement::Return(Copy(RESULT)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[word, word]),
        result: word,
        variables: List::new(&[word, Ty::Bool, word]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn id() -> ItemId {
    ItemId::root("f")
}

fn shelf_with<'a>(name: &'a Name, packed: &'a PackedFunction) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    let defined = specializer::Defined {
        name,
        header: None,
        body: Some(packed),
        hint: specializer::Hint::Unmarked,
        is_generic: false,
    };
    shelf.define(id(), defined);
    shelf
}

fn from_code(packed: &PackedFunction) -> Vec<u8> {
    let name = Name::new("f");
    let shelf = shelf_with(&name, packed);
    specialized_from(&shelf)
}

fn specialized_from<'s, 'a>(shelf: &'s Shelf<'a>) -> Vec<u8> {
    let library = specializer::Library::new(shelf, Vec::new(), CompilationConfig::default());
    specialized_in(&library)
}

fn specialized_in<'a>(library: &'a specializer::Library<'a, 'a>) -> Vec<u8> {
    let mut session = Session::new(id(), library, Policy::new(DEFAULT_FUEL));
    specialized(&mut session)
        .expect("it is compiled")
        .bytes()
        .to_vec()
}

fn specialized(session: &mut Session<'_>) -> Option<Code> {
    match session.function(id()) {
        Ok(mut written) => flat::Backend::new().compile_code(&mut written),
        Err(_idle) => None,
    }
}

/// Whether a register is compared with zero or one.
fn tests_count(code: &[u8]) -> bool {
    for index in 0..code.len() {
        match code[index..] {
            [0x80 | 0x83, 0xF8..=0xFF, 0 | 1, ..] | [0x84 | 0x85, 0xC0..=0xFF, ..] => return true,
            _ => {}
        }
    }
    false
}

#[test]
fn a_short_loop_is_written_out() {
    assert!(!tests_count(&from_code(&repeated(3))));
    assert!(tests_count(&from_code(&repeated(100))));
}

/// Whether the last jump before `ret` is a short one that depends on a test and goes back.
fn tests_to_go_back(code: &[u8]) -> bool {
    let mut is_tested = false;
    for index in 0..code.len() {
        match code[index..] {
            [0x70..=0x7F, 0x80..=0xFF, ..] => is_tested = true,
            [0xEB, 0x80..=0xFF, ..] => is_tested = false,
            _ => {}
        }
    }
    is_tested
}

#[test]
fn a_loop_makes_its_first_test_again() {
    assert!(tests_to_go_back(&from_code(&repeated(100))));
}
