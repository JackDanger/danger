// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions of a pointer to words and a word, and whether their code divides.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, Operand, PackedFunction, Place,
    Projection, Rvalue, Statement, Ty,
};
use o3_worker::Worker;
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

const WORDS: u32 = 0;

pub const ARGUMENT: u32 = 1;

const TEST: u32 = 2;

/// The locals from this one on are words.
pub const FIRST: u32 = 3;

pub fn number(value: u32) -> Operand {
    Constant(WORD, value as u64)
}

fn word(further: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(WORDS),
        ty: WORD,
        projections: List::new(further),
    }
}

pub fn load(body: &mut BodyBuf, to: u32, index: Operand) {
    let further = [Projection::Further(index)];
    body.push(&Statement::Assign(to, Rvalue::Load(word(&further))));
}

pub fn store(body: &mut BodyBuf, index: Operand, value: Operand) {
    let further = [Projection::Further(index)];
    body.push(&Statement::Store(word(&further), value));
}

pub fn at(index: u32) -> Operand {
    Constant(Ty::Usize, index as u64)
}

pub fn set(body: &mut BodyBuf, to: u32, value: Operand) {
    body.push(&Statement::Assign(to, Rvalue::Operand(value)));
}

pub fn compute(body: &mut BodyBuf, to: u32, op: BinaryOp, left: Operand, right: Operand) {
    let value = Rvalue::Binary(op, WORD, left, right);
    body.push(&Statement::Assign(to, value));
}

pub fn when(body: &mut BodyBuf, op: BinaryOp, left: Operand, right: Operand, then: &mut BodyBuf) {
    compute(body, TEST, op, left, right);
    body.push_cond(Copy(TEST), then, &mut BodyBuf::new());
}

/// `first` runs before each test.
pub fn repeat_while(
    body: &mut BodyBuf,
    first: &mut BodyBuf,
    op: BinaryOp,
    left: Operand,
    right: Operand,
    turn: &mut BodyBuf,
) {
    let (mut leave, mut block) = (BodyBuf::new(), BodyBuf::new());
    leave.push(&Statement::Exit(1));
    compute(first, TEST, op, left, right);
    first.push_cond(Copy(TEST), turn, &mut leave);
    block.push_loop(first);
    body.push_block(&mut block);
}

fn function(body: &BodyBuf, words: u32) -> PackedFunction {
    let mut variables = vec![Ty::Bool];
    for _word in 0..words {
        variables.push(WORD);
    }
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull, WORD]),
        result: WORD,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn layouts_of<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("it names no item")
}

fn compiled(
    worker: &mut Worker,
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    signatures: &Signatures<'_>,
) -> Vec<u8> {
    let compiled = worker.compile(ItemId::root("f"), function, layouts, signatures);
    compiled.ok().expect("it is compiled").code.bytes().to_vec()
}

fn code_of(worker: &mut Worker, packed: &PackedFunction) -> Vec<u8> {
    let (function, items) = (packed.get(), ItemMap::new(CompilationConfig::default()));
    let layouts = layouts_of(&function.generics, &items);
    compiled(worker, &function, &layouts, &Signatures::new())
}

/// Whether the code has a `div` of 64 bits by a register.
pub fn divides(body: &BodyBuf, words: u32) -> bool {
    let mut worker = Worker::fresh().expect("there is room");
    let code = code_of(&mut worker, &function(body, words));
    for index in 0..code.len() {
        if let [0x48 | 0x49, 0xF7, 0xF0..=0xF7, ..] = code[index..] {
            return true;
        }
    }
    false
}
