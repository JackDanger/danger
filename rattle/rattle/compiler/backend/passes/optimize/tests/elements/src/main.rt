// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array that is only used at known indices leaves memory. An index past its end stays an index,
//! since the backends refuse such a field even where nothing runs it.


use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, Generics, IntTy, List, Local, PackedFunction, Place,
    Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const BYTE: Ty = Ty::Int(IntTy::U8);

const MAIN: u64 = 1;

fn main() {
    let pool = Pool::new(1);
    for index in [3, 4, 7] {
        let crates = vec![Bodies::new(vec![storing(index)], Vec::new(), Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        report(index, &optimized);
    }
}

fn report(index: u64, bodies: &Bodies) {
    let mut program = Program::new(CompilationConfig::default());
    let own = &bodies.functions()[0];
    let function = &own.source.as_ref().expect("it has a body").function;
    program.add_function(own.id, own.name.as_str(), function.clone());

    let (fields, elements) = count_stores(function.get().body);
    let run = program.run(own.id, &[7], &Options::new());
    println!("index {index}: {fields} fields and {elements} elements stored, {run}");
}

fn count_stores(body: Body<'_>) -> (u32, u32) {
    let (mut fields, mut elements) = (0, 0);
    for statement in body {
        let more = match statement {
            Statement::WithStorage(_, _, inner) | Statement::Cond(_, inner, _) => {
                count_stores(inner)
            }
            Statement::Store(place, _) => match place.projections.clone().next() {
                Some(Projection::Field(..)) => (1, 0),
                _ => (0, 1),
            },
            _ => (0, 0),
        };
        fields += more.0;
        elements += more.1;
    }
    (fields, elements)
}

/// Stores its argument at 1 in a `[u8; 4]`, and at `index` if it is 0. Returns what is at 1.
fn storing(index: u64) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(BYTE, 4));

    let (argument, pointer, is_zero, loaded) = (0, 1, 2, 3);
    let first = [Projection::Element(Constant(Ty::Usize, 1))];
    let second = [Projection::Element(Constant(Ty::Usize, index))];
    let test = Rvalue::Binary(BinaryOp::Eq, BYTE, Copy(argument), Constant(BYTE, 0));
    let mut if_zero = BodyBuf::new();
    if_zero.push(&Statement::Store(at(pointer, &second), Copy(argument)));
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(pointer, &first), Copy(argument)));
    inner.push(&Statement::Assign(is_zero, test));
    inner.push(&Statement::Cond(
        Copy(is_zero),
        if_zero.as_body(),
        BodyBuf::new().as_body(),
    ));
    inner.push(&Statement::Assign(
        loaded,
        Rvalue::Load(at(pointer, &first)),
    ));
    inner.push(&Statement::Return(Copy(loaded)));
    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(
        pointer,
        Ty::Term(0),
        inner.as_body(),
    ));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[BYTE]),
        result: BYTE,
        variables: List::new(&[Ty::NonNull, Ty::Bool, BYTE]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(MAIN),
        name: Name::new("main"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

fn at(pointer: Local, steps: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty: Ty::Term(0),
        projections: List::new(steps),
    }
}
