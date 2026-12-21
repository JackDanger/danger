// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a value stays where it is loaded from, until that memory may change.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, Local, Operand, PackedFunction,
    Place, Rvalue, Statement, Term, TermBuf, Ty,
};
use to_mid::{Lowered, lower};
use x64_backend::Signatures;

const ROW: Ty = Ty::Term(0);

const WORD: Ty = Ty::Int(IntTy::U64);

const ROW_SIZE: u64 = 256;

fn main() {
    show("tested, then stored", &tested(false).get());
    show("a store between", &tested(true).get());
    show("out of unnamed storage", &left(false).get());
    show("out of named storage", &left(true).get());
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

/// It stores the row if its first element is zero.
fn tested(writes_first: bool) -> PackedFunction {
    let zero = Operand::Constant(WORD, 0);
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    if writes_first {
        let word = Place {
            ty: WORD,
            ..row_at(1)
        };
        body.push(&Statement::Store(word, zero));
    }
    let first = Rvalue::Extract(Operand::Copy(2), 0, 0);
    body.push(&Statement::Assign(3, first));
    let test = Rvalue::Binary(BinaryOp::Eq, WORD, Operand::Copy(3), zero);
    body.push(&Statement::Assign(4, test));
    let mut stores = BodyBuf::new();
    stores.push(&Statement::Store(row_at(1), Operand::Copy(2)));
    let skips = BodyBuf::new();
    body.push(&Statement::Cond(Operand::Copy(4), stores.as_body(), skips.as_body()));
    with_row(body)
}

/// It loads the row inside storage, exits from there and stores the row.
fn left(is_named: bool) -> PackedFunction {
    let mut inner = BodyBuf::new();
    if is_named {
        let word = Place {
            ty: WORD,
            ..row_at(5)
        };
        inner.push(&Statement::Store(word, Operand::Constant(WORD, 0)));
    }
    inner.push(&Statement::Assign(2, Rvalue::Load(row_at(0))));
    inner.push(&Statement::Exit(0));
    let mut block = BodyBuf::new();
    block.push(&Statement::WithStorage(5, WORD, inner.as_body()));
    let mut body = BodyBuf::new();
    body.push(&Statement::Block(block.as_body()));
    body.push(&Statement::Store(row_at(1), Operand::Copy(2)));
    with_row(body)
}

/// It takes two pointers.
fn with_row(mut body: BodyBuf) -> PackedFunction {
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
        variables: List::new(&[ROW, WORD, Ty::Bool, Ty::RawPointer]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
