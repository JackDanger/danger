// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A large value is built again right before its store, unless a field has changed since.


use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    Body, BodyBuf, Entry, Function, Generics, IntTy, List, Local, PackedFunction, Place, Rvalue,
    Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U64);

const ROW: Ty = Ty::Term(0);

const ROW_LENGTH: usize = 40;

const MAIN: u64 = 1;

fn main() {
    let pool = Pool::new(1);
    for is_changed in [false, true] {
        let crates = vec![Bodies::new(
            vec![storing(is_changed)],
            Vec::new(),
            Vec::new()
        )];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        let source = optimized.functions()[0].source.as_ref();
        let function = &source.expect("it has a body").function;
        let is_rebuilt = builds_before_store(function.get().body);
        println!("changed {is_changed}: rebuilt {is_rebuilt}");
    }
}

fn builds_before_store(body: Body<'_>) -> bool {
    let mut has_built = false;
    for statement in body {
        if let Statement::Store(..) = statement {
            return has_built;
        }
        has_built = matches!(statement, Statement::Assign(_, Rvalue::Construct(..)));
    }
    false
}

/// Builds a row of its argument, loads a word, and stores the row.
fn storing(is_changed: bool) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(WORD, ROW_LENGTH as u64));

    let (to, from, argument, row, other) = (0, 1, 2, 3, 4);
    let loaded = if is_changed { argument } else { other };
    let fields = [Copy(argument); ROW_LENGTH];
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(
        row,
        Rvalue::Construct(ROW, 0, List::new(&fields)),
    ));
    body.push(&Statement::Assign(loaded, Rvalue::Load(at(from, WORD))));
    body.push(&Statement::Store(at(to, ROW), Copy(row)));
    body.push(&Statement::Return(Copy(loaded)));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::RawPointer, WORD]),
        result: WORD,
        variables: List::new(&[ROW, WORD]),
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

fn at(pointer: Local, ty: Ty) -> Place<'static> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::new(&[]),
    }
}
