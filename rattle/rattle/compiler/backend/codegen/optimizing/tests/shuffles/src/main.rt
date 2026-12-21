// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a shuffle of narrow lanes takes lines on whole words of lanes.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, List, Operand, PackedFunction, Statement, Term,
    TermBuf, Ty, VectorOp,
};
use to_mid::{Lowered, lower};
use x64_backend::Signatures;

const VECTOR: Ty = Ty::Term(0);

fn main() {
    show("even u8", &shuffles(IntTy::U8, 16, 0, 2, 32).get());
    show("odd u16", &shuffles(IntTy::U16, 16, 1, 2, 32).get());
    show("reversed u16", &shuffles(IntTy::U16, 8, 7, 7, 8).get());
    show("rotated u8", &shuffles(IntTy::U8, 32, 3, 1, 32).get());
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

/// Its indices go from `first` by `step`, and wrap around at `end`.
fn shuffles(lane: IntTy, count: u32, first: u32, step: u32, end: u32) -> PackedFunction {
    let mut indices = Vec::new();
    for at in 0..count {
        indices.push((first + at * step) % end);
    }
    let named = List::new(indices.as_slice());
    let shuffle = VectorOp::Shuffle(Operand::Copy(0), Operand::Copy(1), named);
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(2, shuffle));
    function(body, lane, count)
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
