// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    ArmBuf, BodyBuf, Entry, Function, Generics, IntTy, List, PackedFunction, Rvalue, Statement, Ty,
};
use o3_worker::Worker;
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

/// Replaces the argument by a number for each key.
fn push_match(body: &mut BodyBuf, arms: u32, step: u32) {
    let mut all = ArmBuf::new();
    for arm in 0..arms {
        let value = Constant(WORD, (arm as u64).wrapping_mul(7919));
        let mut then = BodyBuf::new();
        then.push(&Statement::Assign(0, Rvalue::Operand(value)));
        all.push_arm(List::new(&[arm.wrapping_mul(step) as u128]), &mut then);
    }
    body.push_switch(Copy(0), &mut all, &mut BodyBuf::new());
}

fn with_matches(matches: u32, arms: u32, step: u32) -> PackedFunction {
    let mut body = BodyBuf::new();
    for _match in 0..matches {
        push_match(&mut body, arms, step);
    }
    body.push(&Statement::Return(Copy(0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[WORD]),
        result: WORD,
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn layouts_of<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("it names no item")
}

fn compiles_with(
    worker: &mut Worker,
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    signatures: &Signatures<'_>,
) -> bool {
    let compiled = worker.compile(ItemId::root("f"), function, layouts, signatures);
    compiled.is_ok()
}

fn compiles_packed(worker: &mut Worker, packed: &PackedFunction) -> bool {
    let (function, items) = (packed.get(), ItemMap::new(CompilationConfig::default()));
    let layouts = layouts_of(&function.generics, &items);
    compiles_with(worker, &function, &layouts, &Signatures::new())
}

fn compiles(matches: u32, arms: u32, step: u32) -> bool {
    let mut worker = Worker::fresh().expect("there is room");
    compiles_packed(&mut worker, &with_matches(matches, arms, step))
}

#[test]
fn one_sparse_match() {
    assert!(compiles(1, 3000, 10));
    assert!(compiles(1, 8000, 10));
}

/// The first would fill the table, if it left no room for the others.
#[test]
fn several_sparse_matches() {
    assert!(compiles(3, 1500, 10));
}
