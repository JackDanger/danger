// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `MaybeUninit` of an array that is filled through a pointer which moves on, and then read as the
//! array, leaves memory. It stays there if it is also read at its own type.


use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, Generics, IntTy, Intrinsic, List, Local, Mode,
    PackedFunction, Place, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const BYTE: Ty = Ty::Int(IntTy::U8);

const ARRAY: Ty = Ty::Term(0);

const COVER: Ty = Ty::Term(1);

const MAIN: u64 = 1;

fn main() {
    let pool = Pool::new(1);
    for is_copied in [false, true] {
        let crates = vec![Bodies::new(
            vec![filling(is_copied)],
            Vec::new(),
            Vec::new()
        )];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        report(is_copied, &optimized);
    }
}

fn report(is_copied: bool, bodies: &Bodies) {
    let mut program = Program::new(CompilationConfig::default());
    let own = &bodies.functions()[0];
    let function = &own.source.as_ref().expect("it has a body").function;
    program.add_function(own.id, own.name.as_str(), function.clone());

    let stores = count_stores(function.get().body);
    let run = program.run(own.id, &[7], &Options::new());
    println!("copied {is_copied}: {stores} stored in memory, {run}");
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

/// Stores 3 and then its argument in a `MaybeUninit<[u8; 2]>`, and returns the second element.
fn filling(is_copied: bool) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(BYTE, 2));
    terms.push(&Term::MaybeUninit(ARRAY));

    let (argument, pointer, address, sum, next, copy, whole, second) = (0, 1, 2, 3, 4, 5, 6, 7);
    let plus_one = BinaryOp::Add(Mode::Strict);
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(pointer, COVER), Constant(COVER, 0)));
    inner.push(&Statement::Store(at(pointer, BYTE), Constant(BYTE, 3)));
    inner.push(&Statement::Assign(
        address,
        Rvalue::Intrinsic(Intrinsic::Addr, List::new(&[Copy(pointer)])),
    ));
    inner.push(&Statement::Assign(
        sum,
        Rvalue::Binary(plus_one, Ty::Usize, Copy(address), Constant(Ty::Usize, 1)),
    ));
    inner.push(&Statement::Assign(
        next,
        Rvalue::Intrinsic(Intrinsic::WithAddr, List::new(&[Copy(pointer), Copy(sum)])),
    ));
    inner.push(&Statement::Store(at(next, BYTE), Copy(argument)));
    if is_copied {
        inner.push(&Statement::Assign(copy, Rvalue::Load(at(pointer, COVER))));
        inner.push(&Statement::Store(at(pointer, COVER), Copy(copy)));
    }
    inner.push(&Statement::Assign(whole, Rvalue::Load(at(pointer, ARRAY))));
    inner.push(&Statement::Assign(
        second,
        Rvalue::Extract(Copy(whole), 0, 1),
    ));
    inner.push(&Statement::Return(Copy(second)));
    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(pointer, COVER, inner.as_body()));

    let variables = [
        Ty::NonNull,
        Ty::Usize,
        Ty::Usize,
        Ty::RawPointer,
        COVER,
        ARRAY,
        BYTE,
    ];
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[BYTE]),
        result: BYTE,
        variables: List::new(&variables),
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
