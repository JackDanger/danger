// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! After a branch that one arm alone gets past, the tested local holds that arm's key.


use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    ArmBuf, BodyBuf, Entry, Function, Generics, IntTy, List, PackedFunction, Place, Preorder,
    Statement, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const MAIN: u64 = 1;

fn main() {
    for open in [1, 2] {
        println!("{open} open: {} switches", switches(testing_twice(open)));
    }
}

fn switches(function: Defined) -> u32 {
    let crates = vec![Bodies::new(vec![function], Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let function = &source.expect("it has a body").function;

    let mut count = 0;
    let mut walk = Preorder::new(function.get().body, ());
    while let Some(statement) = &walk.next_untagged() {
        count += matches!(statement, Statement::Switch(..)) as u32;
        walk.enter(statement, ());
    }
    count
}

/// Returns early unless its argument is below `open`, stores it, and tests it again.
fn testing_twice(open: u128) -> Defined {
    let (to, tested) = (0, 1);
    let mut body = BodyBuf::new();
    let mut arms = ArmBuf::new();
    for key in 0..open {
        arms.push_arm(List::new(&[key]), &mut BodyBuf::new());
    }
    body.push_switch(Copy(tested), &mut arms, &mut returning(7));

    let place = Place {
        pointer: Copy(to),
        ty: WORD,
        projections: List::empty(),
    };
    body.push(&Statement::Store(place, Copy(tested)));
    let mut arms = ArmBuf::new();
    arms.push_arm(List::new(&[0]), &mut returning(8));
    body.push_switch(Copy(tested), &mut arms, &mut returning(9));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull, WORD]),
        result: WORD,
        variables: List::empty(),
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

fn returning(value: u64) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Constant(WORD, value)));
    body
}
