// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that `mul_add` on a vector takes one instruction for each 256 bits.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    BodyBuf, Entry, Format, Function, Generics, List, Mode, PackedFunction, Rvalue, Statement,
    Term, TermBuf, Ty, VectorOp,
};
use o3_worker::Worker;
use x64_backend::Signatures;

const VECTOR: Ty = Ty::Term(0);

fn main() {
    // A vector of up to 56 bytes is returned in general registers, which take it in smaller parts.
    show("f32x8", Format::Binary32, 8);
    show("f32x16", Format::Binary32, 16);
    show("f64x4", Format::Binary64, 4);
    show("f64x8", Format::Binary64, 8);
}

fn show(name: &str, format: Format, count: u32) {
    match widths(&mul_add(Ty::Float(format), count).get()) {
        Some(bits) => println!("{}: packed products of {:?} bits", name, bits),
        None => println!("{}: declined", name),
    }
}

fn mul_add(lane: Ty, count: u32) -> PackedFunction {
    let fused = Rvalue::MulAdd(Mode::AnyNan, lane, Copy(0), Copy(1), Copy(2));
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(3, VectorOp::EachLane(fused)));
    body.push(&Statement::Return(Copy(3)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedSimd(lane, count));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[VECTOR, VECTOR, VECTOR]),
        result: VECTOR,
        variables: List::new(&[VECTOR]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// The width of each `vfmadd231ps` and `vfmadd231pd` in the code.
fn widths(function: &Function<'_>) -> Option<Vec<u32>> {
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).ok()?;
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    let mut worker = Worker::fresh()?;
    let compiled = worker.compile(id, function, &layouts, &signatures).ok()?;

    let mut found = Vec::new();
    for start in compiled.code.bytes().windows(4) {
        if start[0] == 0xC4 && start[1] % 32 == 2 && start[3] == 0xB8 {
            found.push(if start[2] & 4 == 0 { 128 } else { 256 });
        }
    }
    Some(found)
}
