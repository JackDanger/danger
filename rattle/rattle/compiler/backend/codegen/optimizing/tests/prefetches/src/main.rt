// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a prefetch reaches the machine's code.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Entry, Function, Generics, Intrinsic, List, Operand, PackedFunction, Rvalue,
    Statement, Ty,
};
use o3_worker::Worker;
use x64_backend::Signatures;

fn main() {
    let Some(mut worker) = Worker::fresh() else {
        return;
    };
    match hints(&prefetches().get(), &mut worker) {
        Some(count) => println!("{} hints", count),
        None => println!("declined"),
    }
}

/// It prefetches at its parameter and 64 bytes past it.
fn prefetches() -> PackedFunction {
    let offset = [Operand::Copy(0), Operand::Constant(Ty::Isize, 64)];
    let address = Rvalue::Intrinsic(Intrinsic::Offset, List::new(&offset));
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, address));
    for pointer in 0..2 {
        let operands = [Operand::Copy(pointer)];
        let hint = Rvalue::Intrinsic(Intrinsic::Prefetch, List::new(&operands));
        body.push(&Statement::Assign(2, hint));
    }
    body.push(&Statement::Return(Operand::Copy(2)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&[Ty::NonNull, Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// How often the code has the instruction's opcode.
fn hints(function: &Function<'_>, worker: &mut Worker) -> Option<usize> {
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).ok()?;
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    let compiled = worker.compile(id, function, &layouts, &signatures).ok()?;

    let mut count = 0;
    for pair in compiled.code.bytes().windows(2) {
        if pair[0] == 0x0F && pair[1] == 0x18 {
            count += 1;
        }
    }
    Some(count)
}
