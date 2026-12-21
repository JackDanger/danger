// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a value of many words stays in memory between a call and a store.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Operand, PackedFunction, Place,
    Statement, Term, TermBuf, Ty,
};
use o3_homes::{Cut, Spot, plan};

const ROW: Ty = Ty::Term(0);

fn main() {
    show("4 words", 4, false);
    show("12 words", 12, false);
    show("12 floats", 12, true);
}

fn show(name: &str, words: u64, has_float: bool) {
    let packed = stores_result(words);
    let function = packed.get();
    let items = ItemMap::new(CompilationConfig::default());
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return;
    };
    let pointer = Cut {
        local: 0,
        ty: Ty::RawPointer,
        size: 8,
        pieces: 1,
        has_float: false,
        is_vector: false,
    };
    let row = Cut {
        local: 1,
        ty: ROW,
        size: 8 * words,
        pieces: words,
        has_float,
        is_vector: false,
    };
    let spot = plan(&function, &layouts, &[pointer, row]).spots[1];
    let is_in_registers = matches!(spot, Spot::Registers | Spot::Words);
    println!("{}: in registers {}", name, is_in_registers);
}

/// It stores a call's result through its parameter.
fn stores_result(words: u64) -> PackedFunction {
    let place = Place {
        pointer: Operand::Copy(0),
        ty: ROW,
        projections: List::empty(),
    };
    let callee = FunctionRef::Function(ItemId::root("callee"), List::empty());
    let mut body = BodyBuf::new();
    body.push(&Statement::Call(1, callee, List::empty()));
    body.push(&Statement::Store(place, Operand::Copy(1)));
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Int(IntTy::U64), words));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer]),
        result: Ty::Unit,
        variables: List::new(&[ROW]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
