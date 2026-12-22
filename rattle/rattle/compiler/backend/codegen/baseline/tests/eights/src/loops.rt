// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, Operand, Rvalue, Statement, Term,
    TermBuf, Ty, VectorOp,
};
use x64_backend::{Scratch, Signatures};

/// A loop over lanes ends with it.
const JUMP_IF_BELOW: [u8; 2] = [0x0F, 0x82];

fn count_jumps(code: &[u8]) -> usize {
    let mut found: usize = 0;
    for pair in code.windows(2) {
        if pair == JUMP_IF_BELOW.as_slice() {
            found = found.saturating_add(1);
        }
    }
    found
}

fn lay_out<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Option<Layouts<'a>> {
    Layouts::new(generics, &mut items).ok()
}

fn jumps_with<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<usize> {
    let (id, mut scratch) = (ItemId::root("f"), Scratch::new());
    match x64_backend::compile(id, function, layouts, signatures, true, &mut scratch) {
        Ok(compiled) => Some(count_jumps(compiled.code.bytes())),
        Err(_) => None,
    }
}

fn jumps_in<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> Option<usize> {
    let layouts = lay_out(&function.generics, items)?;
    jumps_with(function, &layouts, signatures)
}

/// The locals are two vectors and a word.
fn jumps(lane: IntTy, lanes: u32, body: &BodyBuf, signatures: &Signatures<'_>) -> Option<usize> {
    let mut terms = TermBuf::new();
    let vector = Ty::Term(terms.push(&Term::FixedSimd(Ty::Int(lane), lanes)));
    let variables = [vector, vector, Ty::Int(IntTy::U64)];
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
    jumps_in(&function, &items, signatures)
}

/// The loops that a table's probe takes: a splat, a test and a mask as a number.
fn loops_in_probe(lane: IntTy, lanes: u32, test: BinaryOp) -> Option<usize> {
    let (mut body, none) = (BodyBuf::new(), Signatures::new());
    body.push(&Statement::Vector(0, VectorOp::LaneIndices));
    let before = jumps(lane, lanes, &body, &none)?;

    let ty = Ty::Int(lane);
    let value = Rvalue::Operand(Operand::Constant(ty, 7));
    body.push(&Statement::Vector(1, VectorOp::EachLane(value)));
    let holds = Rvalue::Binary(test, ty, Operand::Copy(0), Operand::Copy(1));
    body.push(&Statement::Vector(0, VectorOp::AllOnesIf(holds)));
    body.push(&Statement::Vector(2, VectorOp::ToBitmask(Operand::Copy(0))));
    jumps(lane, lanes, &body, &none)?.checked_sub(before)
}

#[test]
fn words_of_bytes_take_no_loop() {
    assert!(loops_in_probe(IntTy::U8, 8, BinaryOp::Eq) == Some(0));
    assert!(loops_in_probe(IntTy::U8, 16, BinaryOp::Gt) == Some(0));
    assert!(loops_in_probe(IntTy::I8, 64, BinaryOp::Le) == Some(0));
}

#[test]
fn other_vectors_take_loops() {
    assert!(loops_in_probe(IntTy::U8, 4, BinaryOp::Eq) == Some(3));
    assert!(loops_in_probe(IntTy::U16, 8, BinaryOp::Eq) == Some(3));
}
