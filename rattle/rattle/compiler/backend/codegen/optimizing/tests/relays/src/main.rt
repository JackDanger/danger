// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a value which is only stored is made where it goes.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, Intrinsic, List, Local, Operand, PackedFunction,
    Place, Rvalue, Statement, Term, TermBuf, Ty,
};
use to_mid::{Lowered, lower};
use x64_backend::Signatures;

const ROW: Ty = Ty::Term(0);

/// An array of one row.
const ONCE: Ty = Ty::Term(1);

const TWICE: Ty = Ty::Term(2);

const ROW_SIZE: u64 = 256;

fn main() {
    show("a load", &stores(Rvalue::Load(row_at(0))).get());
    let element = [Operand::Constant(Ty::Int(IntTy::U64), 7)];
    let repeat = Rvalue::Intrinsic(Intrinsic::Repeat(ROW), List::new(&element));
    show("a repeat", &stores(repeat).get());
    let fields = [Operand::Constant(Ty::Int(IntTy::U64), 7); ROW_SIZE as usize / 8];
    show(
        "fields",
        &stores(Rvalue::Construct(ROW, 0, List::new(&fields))).get(),
    );
    show("two stores", &stores_twice().get());
    show("wrapped fields", &wraps(false).get());
    show("wrapped fields that are read again", &wraps(true).get());
    show("a wrapped load", &wraps_loaded().get());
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
        Ok(lowered) => println!(
            "{}: {} copies, {} bytes of the frame",
            name,
            copies(&lowered),
            lowered.graph.area
        ),
        Err(_) => println!("{}: declined", name),
    }
}

fn copies(lowered: &Lowered) -> usize {
    let mut count = 0;
    for instruction in &lowered.graph.instructions {
        if let Inst::Copy { .. } = instruction {
            count += 1;
        }
    }
    count
}

fn row_at(pointer: Local) -> Place<'static> {
    Place {
        pointer: Operand::Copy(pointer),
        ty: ROW,
        projections: List::empty(),
    }
}

fn stores(value: Rvalue<'_>) -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, value));
    body.push(&Statement::Store(row_at(1), Operand::Copy(2)));
    with_row(body)
}

fn stores_twice() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    body.push(&Statement::Store(row_at(1), Operand::Copy(2)));
    body.push(&Statement::Store(row_at(0), Operand::Copy(2)));
    with_row(body)
}

fn at(pointer: Local, ty: Ty) -> Place<'static> {
    Place {
        pointer: Operand::Copy(pointer),
        ty,
        projections: List::empty(),
    }
}

fn around(body: &mut BodyBuf, local: Local, ty: Ty, field: Local) {
    let fields = [Operand::Copy(field)];
    let value = Rvalue::Construct(ty, 0, List::new(&fields));
    body.push(&Statement::Assign(local, value));
}

fn wraps(is_read_again: bool) -> PackedFunction {
    let fields = [Operand::Constant(Ty::Int(IntTy::U64), 7); ROW_SIZE as usize / 8];
    let mut body = BodyBuf::new();
    let row = Rvalue::Construct(ROW, 0, List::new(&fields));
    body.push(&Statement::Assign(2, row));
    around(&mut body, 3, ONCE, 2);
    body.push(&Statement::Store(at(1, ONCE), Operand::Copy(3)));
    if is_read_again {
        around(&mut body, 4, TWICE, 3);
        body.push(&Statement::Store(at(0, TWICE), Operand::Copy(4)));
    }
    with_row(body)
}

fn wraps_loaded() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(at(0, ROW))));
    around(&mut body, 3, ONCE, 2);
    around(&mut body, 4, TWICE, 3);
    body.push(&Statement::Store(at(1, TWICE), Operand::Copy(4)));
    with_row(body)
}

/// It takes two pointers.
fn with_row(mut body: BodyBuf) -> PackedFunction {
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), ROW_SIZE / 8));
    terms.push(&Term::FixedArray(ROW, 1));
    terms.push(&Term::FixedArray(ONCE, 1));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::RawPointer]),
        result: Ty::Unit,
        variables: List::new(&[ROW, ONCE, TWICE]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
