// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the flat backend stores a float to its slot whole.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BinaryOp, BodyBuf, Entry, Format, Function, Generics, List, Mode, Operand, Rvalue, Statement,
    Ty,
};
use x64_backend::Signatures;

const DOUBLE: Ty = Ty::Float(Format::Binary64);

/// More than there are registers.
const LIVE: u32 = 20;

fn add(body: &mut BodyBuf, to: u32, left: u32, right: u32) {
    let operator = BinaryOp::Add(Mode::AnyNan);
    let sum = Rvalue::Binary(operator, DOUBLE, Operand::Copy(left), Operand::Copy(right));
    body.push(&Statement::Assign(to, sum));
}

/// The code of a function that makes many floats, and then adds them up.
fn code() -> Option<Vec<u8>> {
    let mut body = BodyBuf::new();
    for local in 1..LIVE + 1 {
        add(&mut body, local, local - 1, 0);
    }
    for local in 1..LIVE + 1 {
        add(&mut body, LIVE + local, LIVE + local - 1, local);
    }
    body.push(&Statement::Return(Operand::Copy(2 * LIVE)));
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[DOUBLE]),
        result: DOUBLE,
        variables: List::new(&[DOUBLE; 2 * LIVE as usize]),
        entry: Entry::Start,
        body: body.as_body(),
    };

    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).ok()?;
    let mut flat = flat::Backend::new();
    let compiled = flat.compile(ItemId::root("f"), &function, &layouts, &Signatures::new())?;
    Some(compiled.code.bytes().to_vec())
}

fn main() {
    let code = code().unwrap_or_default();
    let stores = code.windows(3).filter(|it| it[1..] == [0x0F, 0x11]);
    let halves = code
        .windows(4)
        .filter(|it| it[0] == 0xF2 && it[2..] == [0x0F, 0x11]);
    println!("some float is stored: {}", stores.count() > 0);
    println!("each is stored whole: {}", halves.count() == 0);
}
