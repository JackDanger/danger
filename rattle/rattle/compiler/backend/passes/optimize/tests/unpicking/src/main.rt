// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An iterator over an array stays in memory if its loop is long and can't be written out.


use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::Projection::{Element, Field};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, Generics, List, Local, Mode, PackedFunction, Place,
    Preorder, Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const MAIN: u64 = 1;

fn main() {
    let pool = Pool::new(1);
    for steps in [1, 60] {
        let crates = vec![Bodies::new(vec![summing(steps)], Vec::new(), Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        report(steps, &optimized);
    }
}

fn report(steps: u32, bodies: &Bodies) {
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
    println!("{steps} steps: {loads} loads");
    println!("  {}", program.run(own.id, &[2], &Options::new()));
}

/// A `[[usize; 3]; 2]` has an index in the first row, and 10 to 12 in the second. From the index that
/// it is given, it adds each element to a number some times over.
fn summing(steps: u32) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(Ty::Usize, 3));
    terms.push(&Term::FixedArray(Ty::Term(0), 2));

    let (argument, pointer, held, found, next, sum, stays) = (0, 1, 2, 3, 4, 5, 6);
    let (first, one) = ([Field(0, 0), Field(0, 0)], Constant(Ty::Usize, 1));
    let mut leaving = BodyBuf::new();
    leaving.push(&Statement::Exit(1));
    let mut turn = BodyBuf::new();
    turn.push(&Statement::Assign(held, Rvalue::Load(at(pointer, &first))));
    let test = Rvalue::Binary(BinaryOp::Lt, Ty::Usize, Copy(held), Constant(Ty::Usize, 3));
    turn.push(&Statement::Assign(stays, test));
    let leave = Statement::Cond(Copy(stays), Body::empty(), leaving.as_body());
    turn.push(&leave);
    let more = Rvalue::Binary(BinaryOp::Add(Mode::Strict), Ty::Usize, Copy(held), one);
    turn.push(&Statement::Assign(next, more));
    turn.push(&Statement::Store(at(pointer, &first), Copy(next)));
    let wanted = [Field(0, 1), Element(Copy(held))];
    let load = Rvalue::Load(at(pointer, &wanted));
    turn.push(&Statement::Assign(found, load));
    for _step in 0..steps {
        let plus = BinaryOp::Add(Mode::Wrapping);
        let value = Rvalue::Binary(plus, Ty::Usize, Copy(sum), Copy(found));
        turn.push(&Statement::Assign(sum, value));
    }
    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(turn.as_body()));

    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(pointer, &first), Copy(argument)));
    for index in 0..3 {
        let (steps, value) = ([Field(0, 1), Field(0, index)], 10 + index as u64);
        let value = Constant(Ty::Usize, value);
        inner.push(&Statement::Store(at(pointer, &steps), value));
    }
    inner.push(&Statement::Assign(sum, Rvalue::Operand(one)));
    inner.push(&Statement::Block(turns.as_body()));
    inner.push(&Statement::Return(Copy(sum)));
    let mut body = BodyBuf::new();
    body.push_storage(pointer, Ty::Term(1), &mut inner);

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::Usize]),
        result: Ty::Usize,
        variables: List::new(&[
            Ty::NonNull,
            Ty::Usize,
            Ty::Usize,
            Ty::Usize,
            Ty::Usize,
            Ty::Bool,
        ]),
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
