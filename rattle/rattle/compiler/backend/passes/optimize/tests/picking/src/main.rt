// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array that is read at an index leaves memory if the same variable holds the index.


use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::Projection::{Element, Field};
use mir::{
    BodyBuf, Entry, Function, Generics, List, Local, PackedFunction, Place, Preorder, Projection,
    Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const MAIN: u64 = 1;

fn main() {
    let pool = Pool::new(1);
    for is_held in [true, false] {
        let crates = vec![Bodies::new(vec![reading(is_held)], Vec::new(), Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        report(is_held, &optimized);
    }
}

fn report(is_held: bool, bodies: &Bodies) {
    let mut program = Program::new(CompilationConfig::default());
    let own = &bodies.functions()[0];
    let function = &own.source.as_ref().expect("it has a body").function;
    program.add_function(own.id, own.name.as_str(), function.clone());

    let mut loads = 0;
    let mut walk = Preorder::new(function.get().body, ());
    while let Some(statement) = &walk.next_untagged() {
        loads += matches!(statement, Statement::Assign(_, Rvalue::Load(_))) as u32;
        walk.enter(statement, ());
    }
    println!("held {is_held}: {loads} loads");
    for index in 0..3 {
        println!("  {}", program.run(own.id, &[index], &Options::new()));
    }
}

/// A `[[usize; 3]; 2]` has its argument in the first row, and 10 to 12 in the second. It returns the
/// one at that index, which it takes from the first row or straight from its argument.
fn reading(is_held: bool) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Usize, 3));
    terms.push(&Term::FixedArray(Ty::Term(0), 2));

    let (argument, pointer, held, found) = (0, 1, 2, 3);
    let first = [Field(0, 0), Field(0, 0)];
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(pointer, &first), Copy(argument)));
    for index in 0..3 {
        let (steps, value) = ([Field(0, 1), Field(0, index)], 10 + index as u64);
        let value = Constant(Ty::Usize, value);
        inner.push(&Statement::Store(at(pointer, &steps), value));
    }
    inner.push(&Statement::Assign(held, Rvalue::Load(at(pointer, &first))));
    let index = if is_held { held } else { argument };
    let wanted = [Field(0, 1), Element(Copy(index))];
    inner.push(&Statement::Assign(
        found,
        Rvalue::Load(at(pointer, &wanted)),
    ));
    inner.push(&Statement::Return(Copy(found)));
    let mut body = BodyBuf::new();
    body.push_storage(pointer, Ty::Term(1), &mut inner);

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::Usize]),
        result: Ty::Usize,
        variables: List::new(&[Ty::NonNull, Ty::Usize, Ty::Usize]),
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
        ty: Ty::Term(1),
        projections: List::new(steps),
    }
}
