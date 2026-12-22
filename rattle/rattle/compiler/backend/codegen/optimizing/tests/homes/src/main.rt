// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a shared home saves a copy, and that a plan which loses a value is refused.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, List, Local, Operand, PackedFunction, Place, Rvalue,
    Statement, Term, TermBuf, Ty,
};
use o3_homes::{Plan, Spot};
use to_mid::{Lowered, lower, lower_by};
use x64_backend::Signatures;

const ROW: Ty = Ty::Term(0);

const ROW_SIZE: u64 = 256;

fn main() {
    let (moving, swapping) = (moves_row(), swaps_rows());
    show(
        "a move with two homes",
        &moving.get(),
        Some(rows_at(Spot::Own)),
    );
    show(
        "a move in one home",
        &moving.get(),
        Some(rows_at(Spot::Shared(0))),
    );
    show("a move as planned", &moving.get(), None);
    show(
        "a swap in one home",
        &swapping.get(),
        Some(rows_at(Spot::Shared(0))),
    );
    show("a swap as planned", &swapping.get(), None);
    show("one word of a row", &opens_row().get(), None);
}

fn show(name: &str, function: &Function<'_>, plan: Option<Plan>) {
    let items = ItemMap::new(CompilationConfig::default());
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return;
    };
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    let lowered = match plan {
        Some(plan) => lower_by(id, function, &layouts, &signatures, plan),
        None => lower(id, function, &layouts, &signatures),
    };
    match lowered {
        Ok(lowered) => println!("{}: {} copies", name, copies(&lowered)),
        Err(_) => println!("{}: refused", name),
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

fn rows_at(spot: Spot) -> Plan {
    Plan {
        spots: vec![
            Spot::Registers,
            Spot::Registers,
            spot,
            spot,
            Spot::Registers,
        ],
        room: ROW_SIZE,
        lasting: Vec::new(),
    }
}

fn row_at(pointer: Local) -> Place<'static> {
    Place {
        pointer: Operand::Copy(pointer),
        ty: ROW,
        projections: List::empty(),
    }
}

fn moves_row() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    body.push(&Statement::Assign(3, Rvalue::Operand(Operand::Copy(2))));
    body.push(&Statement::Store(row_at(1), Operand::Copy(3)));
    with_two_rows(body)
}

fn swaps_rows() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    body.push(&Statement::Assign(3, Rvalue::Load(row_at(1))));
    body.push(&Statement::Store(row_at(1), Operand::Copy(2)));
    body.push(&Statement::Store(row_at(0), Operand::Copy(3)));
    with_two_rows(body)
}

fn opens_row() -> PackedFunction {
    let word = Place {
        ty: Ty::Int(IntTy::U64),
        ..row_at(1)
    };
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    let third = Rvalue::Extract(Operand::Copy(2), 0, 3);
    body.push(&Statement::Assign(4, third));
    body.push(&Statement::Store(word, Operand::Copy(4)));
    with_two_rows(body)
}

/// It takes two pointers.
fn with_two_rows(mut body: BodyBuf) -> PackedFunction {
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), ROW_SIZE / 8));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::RawPointer]),
        result: Ty::Unit,
        variables: List::new(&[ROW, ROW, Ty::Int(IntTy::U64)]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
