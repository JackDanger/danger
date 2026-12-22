// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the flat backend moves no float to keep an operand.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BinaryOp, BodyBuf, Entry, Format, Function, Generics, List, Mode, Operand, Rvalue, Statement,
    Ty,
};
use x64_backend::Signatures;

const DOUBLE: Ty = Ty::Float(Format::Binary64);

/// The size of a function that takes one parameter from the other.
fn size_of_difference(left: u32, right: u32) -> Option<usize> {
    let (operator, mut body) = (BinaryOp::Sub(Mode::AnyNan), BodyBuf::new());
    let difference = Rvalue::Binary(operator, DOUBLE, Operand::Copy(left), Operand::Copy(right));
    body.push(&Statement::Assign(2, difference));
    body.push(&Statement::Return(Operand::Copy(2)));
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[DOUBLE, DOUBLE]),
        result: DOUBLE,
        variables: List::new(&[DOUBLE]),
        entry: Entry::Start,
        body: body.as_body(),
    };

    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).ok()?;
    let mut flat = flat::Backend::new();
    let compiled = flat.compile(ItemId::root("f"), &function, &layouts, &Signatures::new())?;
    Some(compiled.code.bytes().len())
}

fn main() {
    let size = size_of_difference(0, 1);
    let is_same = size.is_some() && size == size_of_difference(1, 0);
    println!("the order of the operands adds no code: {}", is_same);
}
