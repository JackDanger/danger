// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a parameter may stay where its argument is, unless the plan writes there.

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
    let (reads, swaps, writes) = (reads_row(), swaps_row(), writes_row());
    let stays = Spot::Parameter;
    show(
        "a row with a home",
        &reads.get(),
        Some(plan(Spot::Own, Spot::Own)),
    );
    show(
        "a row that stays",
        &reads.get(),
        Some(plan(stays, Spot::Own)),
    );
    show("a row as planned", &reads.get(), None);
    show(
        "a result that may lie over it",
        &swaps.get(),
        Some(plan(stays, Spot::Result(0))),
    );
    show("that result as planned", &swaps.get(), None);
    show(
        "a row that is written",
        &writes.get(),
        Some(plan(stays, Spot::Own)),
    );
    show("a part that is read in parts", &reads_part().get(), None);
    let stores = stores_part();
    show("a part that is stored", &stores.get(), None);
    for (name, offset) in [
        ("a part in its place", ROW_SIZE),
        ("a part beside its place", 0),
    ] {
        let inside = Spot::Inside(1, offset);
        show(name, &stores.get(), Some(plan(stays, inside)));
    }
    show("a part that ends a part", &stores_end().get(), None);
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
        Ok(lowered) if lowered.refused_plan => println!("{}: planned again", name),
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

fn plan(parameter: Spot, variable: Spot) -> Plan {
    Plan {
        spots: vec![Spot::Registers, parameter, variable],
        room: 0,
        lasting: vec![vec![1]],
    }
}

fn row_at(pointer: Local) -> Place<'static> {
    Place {
        pointer: Operand::Copy(pointer),
        ty: ROW,
        projections: List::empty(),
    }
}

fn reads_row() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Store(row_at(0), Operand::Copy(1)));
    returning(body, 1)
}

fn swaps_row() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    body.push(&Statement::Store(row_at(0), Operand::Copy(1)));
    returning(body, 2)
}

fn writes_row() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, Rvalue::Load(row_at(0))));
    returning(body, 1)
}

/// It takes eight rows of eight numbers, cuts one out, and returns a number of it.
fn reads_part() -> PackedFunction {
    let (number, part, whole) = (Ty::Int(IntTy::U32), Ty::Term(0), Ty::Term(1));
    let mut body = BodyBuf::new();
    for (target, index) in [(1, 2), (2, 5)] {
        let field = Rvalue::Extract(Operand::Copy(target - 1), 0, index);
        body.push(&Statement::Assign(target, field));
    }
    body.push(&Statement::Return(Operand::Copy(2)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(number, 8));
    terms.push(&Term::FixedArray(part, 8));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[whole]),
        result: number,
        variables: List::new(&[part, number]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// It takes a pointer and four rows, and stores the second.
fn stores_part() -> PackedFunction {
    let mut body = BodyBuf::new();
    let second = Rvalue::Extract(Operand::Copy(1), 0, 1);
    body.push(&Statement::Assign(2, second));
    body.push(&Statement::Store(row_at(0), Operand::Copy(2)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), ROW_SIZE / 8));
    terms.push(&Term::FixedArray(ROW, 4));
    storing(body, terms, Ty::Term(1), &[ROW])
}

/// The same for the last of two rows in a part, whose last word passes the part's end.
fn stores_end() -> PackedFunction {
    let mut body = BodyBuf::new();
    for (target, index) in [(2, 0), (3, 1)] {
        let field = Rvalue::Extract(Operand::Copy(target - 1), 0, index);
        body.push(&Statement::Assign(target, field));
    }
    body.push(&Statement::Store(row_at(0), Operand::Copy(3)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U32), 65));
    terms.push(&Term::FixedArray(ROW, 2));
    terms.push(&Term::FixedArray(Ty::Term(1), 2));
    storing(body, terms, Ty::Term(2), &[Ty::Term(1), ROW])
}

fn storing(mut body: BodyBuf, terms: TermBuf, whole: Ty, variables: &[Ty]) -> PackedFunction {
    body.push(&Statement::Return(Operand::Copy(0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, whole]),
        result: Ty::RawPointer,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// It takes a pointer and a row.
fn returning(mut body: BodyBuf, local: Local) -> PackedFunction {
    body.push(&Statement::Return(Operand::Copy(local)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), ROW_SIZE / 8));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, ROW]),
        result: ROW,
        variables: List::new(&[ROW]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
