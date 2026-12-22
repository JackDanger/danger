// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a local in the result's place saves a copy, unless the plan loses a value.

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
    let (one, two) = (returns_row(), returns_first());
    show("a row with a home", &one.get(), Some(rows_at(Spot::Own)));
    show(
        "a row in the result's place",
        &one.get(),
        Some(rows_at(Spot::Result(0))),
    );
    show(
        "a row past the result's place",
        &one.get(),
        Some(rows_at(Spot::Result(8))),
    );
    show("a row as planned", &one.get(), None);
    show(
        "two rows in the result's place",
        &two.get(),
        Some(rows_at(Spot::Result(0))),
    );
    show("two rows as planned", &two.get(), None);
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
        spots: vec![Spot::Registers, Spot::Registers, spot, spot],
        room: 0,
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

fn returns_row() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    returns_local(body)
}

fn returns_first() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    body.push(&Statement::Assign(3, Rvalue::Load(row_at(1))));
    body.push(&Statement::Store(row_at(0), Operand::Copy(3)));
    returns_local(body)
}

/// It takes two pointers.
fn returns_local(mut body: BodyBuf) -> PackedFunction {
    body.push(&Statement::Return(Operand::Copy(2)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), ROW_SIZE / 8));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::RawPointer]),
        result: ROW,
        variables: List::new(&[ROW, ROW]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
