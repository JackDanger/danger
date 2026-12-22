// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a copy between a pointer's memory and a place of the caller's is known to be apart, and
//! that one between two pointers isn't.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, List, Local, Operand, PackedFunction, Place, Rvalue,
    Statement, Term, TermBuf, Ty,
};
use to_mid::{Lowered, lower};
use x64_backend::Signatures;

const ROW: Ty = Ty::Term(0);

const ROW_SIZE: u64 = 288;

fn main() {
    show("an argument is stored", &stores_argument().get());
    show("the result is loaded", &loads_result().get());
    show("a row is moved", &moves_row().get());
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
        Ok(lowered) => {
            let [overlapping, apart] = copies(&lowered);
            println!("{}: {} apart, {} may overlap", name, apart, overlapping);
        }
        Err(_) => println!("{}: declined", name),
    }
}

/// Those that may overlap, and those that are apart.
fn copies(lowered: &Lowered) -> [usize; 2] {
    let mut counts = [0, 0];
    for instruction in &lowered.graph.instructions {
        if let Inst::Copy { apart, .. } = instruction {
            counts[*apart as usize] += 1;
        }
    }
    counts
}

fn row_at(pointer: Local) -> Place<'static> {
    Place {
        pointer: Operand::Copy(pointer),
        ty: ROW,
        projections: List::empty(),
    }
}

fn stores_argument() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Store(row_at(0), Operand::Copy(1)));
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
    function(body, &[Ty::RawPointer, ROW], Ty::Unit, &[])
}

fn loads_result() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, Rvalue::Load(row_at(0))));
    body.push(&Statement::Return(Operand::Copy(1)));
    function(body, &[Ty::RawPointer], ROW, &[ROW])
}

/// Two pointers may reach the same bytes.
fn moves_row() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    body.push(&Statement::Store(row_at(1), Operand::Copy(2)));
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
    function(body, &[Ty::RawPointer, Ty::RawPointer], Ty::Unit, &[ROW])
}

fn function(body: BodyBuf, parameters: &[Ty], returned: Ty, variables: &[Ty]) -> PackedFunction {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), ROW_SIZE / 8));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(parameters),
        result: returned,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
