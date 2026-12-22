// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that storage which a value fills, or goes back to, lies where that value is.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, List, Local, Operand, PackedFunction, Place,
    Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use to_mid::{Lowered, lower};
use x64_backend::Signatures;

const ROW: Ty = Ty::Term(0);

const WORD: Ty = Ty::Int(IntTy::U64);

const ROW_SIZE: u64 = 256;

fn main() {
    show("no spare local", &changes(&[], false).get());
    show("a spare local", &changes(&[ROW], false).get());
    show("an address that leaves", &changes(&[ROW], true).get());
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
        Ok(lowered) => println!("{}: {} copies", name, copies(&lowered)),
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

/// It copies a row to storage, changes an element there, and returns the row.
fn changes(spares: &[Ty], leaves: bool) -> PackedFunction {
    let steps = [Projection::Element(Operand::Copy(1))];
    let element = Place {
        projections: List::new(&steps),
        ..row_at(3)
    };
    let word = Place {
        ty: Ty::RawPointer,
        ..row_at(0)
    };
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(row_at(3), Operand::Copy(2)));
    if leaves {
        inner.push(&Statement::Store(word, Operand::Copy(3)));
    }
    inner.push(&Statement::Store(element, Operand::Constant(WORD, 7)));
    inner.push(&Statement::Assign(4, Rvalue::Load(row_at(3))));
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    body.push(&Statement::WithStorage(3, ROW, inner.as_body()));
    body.push(&Statement::Return(Operand::Copy(4)));

    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(WORD, ROW_SIZE / 8));
    let mut variables = vec![ROW, Ty::RawPointer, ROW];
    variables.extend_from_slice(spares);
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, WORD]),
        result: ROW,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
