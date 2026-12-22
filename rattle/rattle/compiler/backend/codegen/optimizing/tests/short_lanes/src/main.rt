// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a splat of a short lane and the magnitude of each lane take one instruction.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, Local, Mode, PackedFunction, Place,
    Rvalue, Statement, Term, TermBuf, Ty, UnaryOp, VectorOp,
};
use o3_worker::Worker;
use x64_backend::Signatures;

fn main() {
    let Some(mut worker) = Worker::fresh() else {
        return;
    };
    for (lane, count) in [(IntTy::I8, 32), (IntTy::I16, 16)] {
        for in_memory in [true, false] {
            let function = distances(Ty::Int(lane), count, in_memory);
            match wide_opcodes(&function.get(), &mut worker) {
                Some((splats, sizes)) => println!("{count} lanes: {splats} splat, {sizes} abs"),
                None => println!("declined"),
            }
        }
    }
}

fn at<'a>(pointer: Local, ty: Ty) -> Place<'a> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::empty(),
    }
}

/// It replaces each lane of a vector by its distance from a number, which is given or pointed to.
fn distances(lane: Ty, count: u32, in_memory: bool) -> PackedFunction {
    let mut terms = TermBuf::new();
    let vector = Ty::Term(terms.push(&Term::FixedSimd(lane, count)));
    let number = if in_memory {
        Rvalue::Load(at(1, lane))
    } else {
        Rvalue::Operand(Copy(2))
    };
    let splat = Rvalue::Operand(Copy(4));
    let less = Rvalue::Binary(BinaryOp::Sub(Mode::Wrapping), lane, Copy(3), Copy(5));
    let size = Rvalue::Unary(UnaryOp::Abs(Mode::Wrapping), lane, Copy(6));
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(3, Rvalue::Load(at(0, vector))));
    body.push(&Statement::Assign(4, number));
    body.push(&Statement::Vector(5, VectorOp::EachLane(splat)));
    body.push(&Statement::Vector(6, VectorOp::EachLane(less)));
    body.push(&Statement::Vector(7, VectorOp::EachLane(size)));
    body.push(&Statement::Store(at(0, vector), Copy(7)));
    body.push(&Statement::Return(Copy(4)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::NonNull, lane]),
        result: lane,
        variables: List::new(&[vector, lane, vector, vector, vector]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// How often the code has the opcodes of `vpbroadcast` and of `vpabs` on 256 bits.
fn wide_opcodes(function: &Function<'_>, worker: &mut Worker) -> Option<(usize, usize)> {
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).ok()?;
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    let compiled = worker.compile(id, function, &layouts, &signatures).ok()?;

    let (mut splats, mut sizes) = (0, 0);
    for pair in compiled.code.bytes().windows(2) {
        match (pair[0], pair[1]) {
            (0x7D, 0x78 | 0x79) => splats += 1,
            (0x7D, 0x1C | 0x1D) => sizes += 1,
            _ => {}
        }
    }
    Some((splats, sizes))
}
