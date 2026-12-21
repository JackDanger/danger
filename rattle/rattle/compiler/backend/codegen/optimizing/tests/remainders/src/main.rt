// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that O3 takes the remainder of floats.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BinaryOp, BodyBuf, Entry, Format, Function, Generics, List, Mode, Operand, PackedFunction,
    Rvalue, Statement, Ty,
};
use o3_worker::Worker;
use x64_backend::Signatures;

fn main() {
    let Some(mut worker) = Worker::fresh() else {
        return;
    };
    for (name, format) in [("32", Format::Binary32), ("64", Format::Binary64)] {
        let takes = compiles(&divides(Ty::MaybeNan(format)).get(), &mut worker);
        println!("{} bits: {}", name, takes);
    }
}

/// Returns what is left of its first argument.
fn divides(ty: Ty) -> PackedFunction {
    let op = BinaryOp::Rem(Mode::AnyNan);
    let left = Rvalue::Binary(op, ty, Operand::Copy(0), Operand::Copy(1));
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, left));
    body.push(&Statement::Return(Operand::Copy(2)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[ty, ty]),
        result: ty,
        variables: List::new(&[ty]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn compiles(function: &Function<'_>, worker: &mut Worker) -> bool {
    let items = ItemMap::new(CompilationConfig::default());
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return false;
    };
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    worker.compile(id, function, &layouts, &signatures).is_ok()
}
