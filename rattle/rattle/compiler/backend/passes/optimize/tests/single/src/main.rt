// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array of one element leaves memory though its index follows data. A longer one stays there.


use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    Body, BodyBuf, Entry, Function, Generics, IntTy, List, PackedFunction, Place, Projection,
    Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const BYTE: Ty = Ty::Int(IntTy::U8);

const ROW: Ty = Ty::Term(0);

const MAIN: u64 = 1;

fn main() {
    let pool = Pool::new(1);
    for count in [1, 2] {
        let crates = vec![Bodies::new(vec![indexing(count)], Vec::new(), Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        report(count, &optimized);
    }
}

fn report(count: u64, bodies: &Bodies) {
    let mut program = Program::new(CompilationConfig::default());
    let own = &bodies.functions()[0];
    let function = &own.source.as_ref().expect("it has a body").function;
    program.add_function(own.id, own.name.as_str(), function.clone());

    let stores = count_stores(function.get().body);
    let run = program.run(own.id, &[0], &Options::new());
    println!("{count} elements: {stores} stored in memory, {run}");
}

fn count_stores(body: Body<'_>) -> u32 {
    let mut stores = 0;
    for statement in body {
        match statement {
            Statement::WithStorage(_, _, inner) => stores += count_stores(inner),
            Statement::Store(..) => stores += 1,
            _ => {}
        }
    }
    stores
}

/// Fills a `[u8; count]`, stores 7 at the index that it is given, and returns what lies there.
fn indexing(count: u64) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(BYTE, count));

    let (index, pointer, row, found) = (0, 1, 2, 3);
    let bytes = vec![Constant(BYTE, 1); count as usize];
    let element = [Projection::Element(Copy(index))];

    let mut inner = BodyBuf::new();
    inner.push(&Statement::Assign(
        row,
        Rvalue::Construct(ROW, 0, List::new(&bytes)),
    ));
    inner.push(&Statement::Store(at(pointer, &[]), Copy(row)));
    inner.push(&Statement::Store(at(pointer, &element), Constant(BYTE, 7)));
    inner.push(&Statement::Assign(
        found,
        Rvalue::Load(at(pointer, &element)),
    ));
    inner.push(&Statement::Return(Copy(found)));
    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(pointer, ROW, inner.as_body()));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::Usize]),
        result: BYTE,
        variables: List::new(&[Ty::NonNull, ROW, BYTE]),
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

fn at(pointer: u32, steps: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty: ROW,
        projections: List::new(steps),
    }
}
