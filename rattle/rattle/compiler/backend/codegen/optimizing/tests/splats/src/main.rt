// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a splat, a bitmask and a widening of 256 bits get instructions of that width.

mod widenings;

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, Local, PackedFunction, Place,
    Rvalue, Statement, Term, TermBuf, Ty, VectorOp,
};
use o3_worker::Worker;
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

fn main() {
    let Some(mut worker) = Worker::fresh() else {
        return;
    };
    for (lane, count) in [(IntTy::I32, 8), (IntTy::I64, 4)] {
        match wide_opcodes(&finds(Ty::Int(lane), count).get(), &mut worker) {
            Some((splats, masks)) => println!("{count} lanes: {splats} splat, {masks} bitmask"),
            None => println!("declined"),
        }
    }
    widenings::all(&mut worker);
}

fn load<'a>(pointer: Local, ty: Ty) -> Rvalue<'a> {
    Rvalue::Load(Place {
        pointer: Copy(pointer),
        ty,
        projections: List::empty(),
    })
}

/// Given pointers to a vector and to a number, it returns which lanes are that number.
fn finds(lane: Ty, count: u32) -> PackedFunction {
    let mut terms = TermBuf::new();
    let vector = Ty::Term(terms.push(&Term::FixedSimd(lane, count)));
    let splat = VectorOp::EachLane(Rvalue::Operand(Copy(3)));
    let test = VectorOp::AllOnesIf(Rvalue::Binary(BinaryOp::Eq, lane, Copy(2), Copy(4)));
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, load(0, vector)));
    body.push(&Statement::Assign(3, load(1, lane)));
    body.push(&Statement::Vector(4, splat));
    body.push(&Statement::Vector(5, test));
    body.push(&Statement::Vector(6, VectorOp::ToBitmask(Copy(5))));
    body.push(&Statement::Return(Copy(6)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::NonNull]),
        result: WORD,
        variables: List::new(&[vector, lane, vector, vector, WORD]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// How often the code has the opcodes of `vpbroadcast` and of `vmovmsk` on 256 bits.
fn wide_opcodes(function: &Function<'_>, worker: &mut Worker) -> Option<(usize, usize)> {
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).ok()?;
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    let compiled = worker.compile(id, function, &layouts, &signatures).ok()?;

    let (mut splats, mut masks) = (0, 0);
    for pair in compiled.code.bytes().windows(2) {
        match (pair[0], pair[1]) {
            (0x7D, 0x58 | 0x59) => splats += 1,
            (0xFC | 0xFD, 0x50) => masks += 1,
            _ => {}
        }
    }
    Some((splats, masks))
}
