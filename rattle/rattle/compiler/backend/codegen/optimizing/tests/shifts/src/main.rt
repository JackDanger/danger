// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a shift by a count in each lane takes lines on whole words of lanes.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, Mode, Operand, PackedFunction,
    Rvalue, Statement, Term, TermBuf, Ty, VectorOp,
};
use to_mid::{Lowered, lower};
use x64_backend::Signatures;

const VECTOR: Ty = Ty::Term(0);

fn main() {
    let (left, right) = (BinaryOp::Shl(Mode::Wrapping), BinaryOp::Shr(Mode::Wrapping));
    // No instruction shifts bytes by differing counts, and by words it is slower than by lanes.
    show("u8 left", &shifts(left, IntTy::U8, 16).get());
    show("u8 left by one count", &shifts_by_number(left).get());
    show("i16 right", &shifts(right, IntTy::I16, 8).get());
    show("u32 left", &shifts(left, IntTy::U32, 4).get());
    show("u64 right", &shifts(right, IntTy::U64, 2).get());
    show("i64 right", &shifts(right, IntTy::I64, 2).get());
}

fn show(name: &str, function: &Function<'_>) {
    let items = ItemMap::new(CompilationConfig::default());
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return;
    };
    match lower(
        ItemId::root("tested"),
        function,
        &layouts,
        &Signatures::new(),
    ) {
        Ok(lowered) => println!("{}: {} lines on lanes", name, lines(&lowered)),
        Err(_) => println!("{}: declined", name),
    }
}

fn lines(lowered: &Lowered) -> usize {
    let mut count = 0;
    for instruction in &lowered.graph.instructions {
        if let Inst::Lanes { .. } = instruction {
            count += 1;
        }
    }
    count
}

/// It shifts its first parameter by its second.
fn shifts(op: BinaryOp, lane: IntTy, count: u32) -> PackedFunction {
    let shift = Rvalue::Binary(op, Ty::Int(lane), Operand::Copy(0), Operand::Copy(1));
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(2, VectorOp::EachLane(shift)));
    function(body, lane, count)
}

/// It first puts one number in each lane of its second parameter.
fn shifts_by_number(op: BinaryOp) -> PackedFunction {
    let lane = Ty::Int(IntTy::U8);
    let spread = Rvalue::Operand(Operand::Constant(lane, 3));
    let shift = Rvalue::Binary(op, lane, Operand::Copy(0), Operand::Copy(1));
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(1, VectorOp::EachLane(spread)));
    body.push(&Statement::Vector(2, VectorOp::EachLane(shift)));
    function(body, IntTy::U8, 16)
}

fn function(mut body: BodyBuf, lane: IntTy, count: u32) -> PackedFunction {
    body.push(&Statement::Return(Operand::Copy(2)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedSimd(Ty::Int(lane), count));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[VECTOR, VECTOR]),
        result: VECTOR,
        variables: List::new(&[VECTOR]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
