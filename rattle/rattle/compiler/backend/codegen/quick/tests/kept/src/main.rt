// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks which words get a register that calls keep from the flat backend, and where others are saved.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    BinaryOp, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Mode, Rvalue,
    Statement, Ty,
};
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

const PUSH_RBX: u8 = 0x53;

/// What follows the mode in an address that counts from `rsp`.
const FROM_RSP: u8 = 0x24;

/// The parameters: a function, a word and a flag.
const CALLEE: u32 = 0;

const FACTOR: u32 = 1;

const FLAG: u32 = 2;

/// The first of the variables, which are all words.
const RESULT: u32 = 3;

const VARIABLES: usize = 8;

fn compiled(body: &BodyBuf) -> Vec<u8> {
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::RawPointer, WORD, Ty::Bool]),
        result: WORD,
        variables: List::new(&[WORD; VARIABLES]),
        entry: Entry::Start,
        body: body.as_body(),
    };
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).expect("it names no item");
    let id = ItemId::root("f");
    let compiled = flat::Backend::new().compile(id, &function, &layouts, &Signatures::new());
    compiled.expect("it is compiled").code.bytes().to_vec()
}

fn call(body: &mut BodyBuf) {
    let callee = FunctionRef::IndirectC(Copy(CALLEE));
    body.push(&Statement::Call(RESULT, callee, List::empty()));
}

fn multiply(body: &mut BodyBuf, to: u32, left: u32, right: u32) {
    let product = Rvalue::Binary(BinaryOp::Mul(Mode::Wrapping), WORD, Copy(left), Copy(right));
    body.push(&Statement::Assign(to, product));
}

/// Each variable after the result is the one before it, times the factor.
fn make_words(body: &mut BodyBuf) {
    let mut before = FACTOR;
    for local in RESULT + 1..RESULT + VARIABLES as u32 {
        multiply(body, local, before, FACTOR);
        before = local;
    }
}

fn frame_uses(body: &BodyBuf) -> usize {
    let code = compiled(body);
    code.iter().filter(|byte| **byte == FROM_RSP).count()
}

/// Whether it saves a register, to multiply what a call gives by a parameter.
fn saves(uses: u32) -> bool {
    let mut body = BodyBuf::new();
    call(&mut body);
    for _ in 0..uses {
        multiply(&mut body, RESULT, RESULT, FACTOR);
    }
    body.push(&Statement::Return(Copy(RESULT)));
    compiled(&body).first() == Some(&PUSH_RBX)
}

/// It uses each word once after a call, but the last this often.
fn with_heavy_word(uses: u32) -> usize {
    let mut body = BodyBuf::new();
    let last = RESULT + VARIABLES as u32 - 1;
    make_words(&mut body);
    call(&mut body);
    for _ in 0..uses {
        multiply(&mut body, RESULT, RESULT, last);
    }
    for local in RESULT + 1..last {
        multiply(&mut body, RESULT, RESULT, local);
    }
    body.push(&Statement::Return(Copy(RESULT)));
    frame_uses(&body)
}

/// How often it names its frame before its first test. A loop writes each word, and may then call.
fn before_call() -> usize {
    let (mut body, mut turn) = (BodyBuf::new(), BodyBuf::new());
    let mut arm = BodyBuf::new();
    make_words(&mut body);
    for local in RESULT + 1..RESULT + VARIABLES as u32 {
        multiply(&mut turn, local, local, local);
    }
    multiply(&mut arm, FACTOR, FACTOR, FACTOR);
    call(&mut arm);
    turn.push_cond(Copy(FLAG), &mut arm, &mut BodyBuf::new());
    body.push_loop(&mut turn);

    let code = compiled(&body);
    let before = code
        .iter()
        .take_while(|byte| !matches!(**byte, 0x74 | 0x75));
    before.filter(|byte| **byte == FROM_RSP).count()
}

/// What `sub rsp` takes, where more words than there are registers cross each of these calls.
fn frame_after(calls: u32) -> Option<u8> {
    let mut body = BodyBuf::new();
    for _ in 0..calls {
        make_words(&mut body);
        call(&mut body);
        for local in RESULT + 1..RESULT + VARIABLES as u32 {
            multiply(&mut body, FACTOR, RESULT, local);
            multiply(&mut body, RESULT, RESULT, FACTOR);
        }
    }
    body.push(&Statement::Return(Copy(RESULT)));
    let code = compiled(&body);
    let found = code
        .windows(4)
        .find(|it| it.starts_with(&[0x48, 0x83, 0xEC]));
    found?.last().copied()
}

fn main() {
    println!("1 use saves a register: {}", saves(1));
    println!("4 uses save a register: {}", saves(4));
    let is_kept = with_heavy_word(4) == with_heavy_word(8);
    println!("the word that weighs the most is kept: {is_kept}");
    println!("uses of the frame before a rare call, where words are saved: {}", before_call());
    let is_shared = frame_after(40).is_some() && frame_after(40) == frame_after(80);
    println!("more calls take no more of the frame: {is_shared}");
}
