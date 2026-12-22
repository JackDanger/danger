// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two shapes that take minutes if each of their links costs a walk over the others.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    ArmBuf, BodyBuf, Entry, Function, Generics, IntTy, List, Local, PackedFunction, Rvalue,
    Statement, Ty,
};
use specializer::{DEFAULT_FUEL, Defined, Hint, Library, Policy, Session, Shelf};

const WORD: Ty = Ty::Int(IntTy::U64);

const KEY: Local = 0;

const FIRST: Local = 1;

const LINKS: u32 = 100_000;

fn main() {
    println!("shifts: {}", is_written(shifts()));
    println!("nested blocks: {}", is_written(nested_blocks()));
}

/// Each variable takes the value of the next one, and only the first is read after the loop.
fn shifts() -> BodyBuf {
    let (mut body, mut turn) = (BodyBuf::new(), BodyBuf::new());
    for local in FIRST..FIRST + LINKS {
        body.push(&Statement::Assign(local, Rvalue::Operand(Copy(KEY))));
        let next = if local < LINKS { local + 1 } else { KEY };
        turn.push(&Statement::Assign(local, Rvalue::Operand(Copy(next))));
    }
    exit_if(0, 1, &mut turn);
    let mut block = BodyBuf::new();
    block.push_loop(&mut turn);
    body.push_block(&mut block);
    body.push(&Statement::Return(Copy(FIRST)));
    body
}

/// Each block may be left early, and ends by leaving after the one inside it.
fn nested_blocks() -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Copy(KEY)));
    for key in 0..LINKS {
        let mut outer = BodyBuf::new();
        exit_if(key, 0, &mut outer);
        outer.push_block(&mut body);
        outer.push(&Statement::Exit(0));
        body = outer;
    }
    let mut whole = BodyBuf::new();
    whole.push_block(&mut body);
    whole.push(&Statement::Return(Copy(KEY)));
    whole
}

fn exit_if(key: u32, depth: u32, body: &mut BodyBuf) {
    let (mut arms, mut leave) = (ArmBuf::new(), BodyBuf::new());
    leave.push(&Statement::Exit(depth));
    arms.push_arm(List::new(&[key as u128]), &mut leave);
    body.push_switch(Copy(KEY), &mut arms, &mut BodyBuf::new());
}

fn is_written(body: BodyBuf) -> bool {
    let variables = vec![WORD; LINKS as usize];
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[WORD]),
        result: WORD,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    let name = Name::new("f");
    let mut shelf = Shelf::new();
    let defined = Defined {
        name: &name,
        header: None,
        body: Some(&packed),
        hint: Hint::Unmarked,
        is_generic: false,
    };
    shelf.define(ItemId::root("f"), defined);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let mut session = Session::new(ItemId::root("f"), &library, Policy::new(DEFAULT_FUEL));
    session.function(ItemId::root("f")).is_ok()
}
