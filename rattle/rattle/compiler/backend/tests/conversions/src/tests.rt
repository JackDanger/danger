// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Entry, Format, Function, Generics, IntTy, List, Mode, PackedFunction,
    Rvalue, Statement, Ty,
};
use o3_worker::Worker;
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

const FLOAT: Ty = Ty::Float(Format::Binary64);

/// It keeps these bits of its argument, and converts the result.
fn converting(mask: u64) -> PackedFunction {
    let mut body = BodyBuf::new();
    let kept = Rvalue::Binary(BinaryOp::BitAnd, WORD, Copy(0), Constant(WORD, mask));
    body.push(&Statement::Assign(0, kept));
    let cast = Rvalue::RoundingCast(Mode::Strict, WORD, FLOAT, Copy(0));
    body.push(&Statement::Assign(1, cast));
    body.push(&Statement::Return(Copy(1)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[WORD]),
        result: FLOAT,
        variables: List::new(&[FLOAT]),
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

/// Whether the code has `vcvtsi2sd` from 64 bits.
fn converts_signed(mask: u64) -> bool {
    let mut worker = Worker::fresh().expect("there is room");
    let code = code_of(&mut worker, &converting(mask));
    for index in 0..code.len() {
        if let [0xC4, _, sizes, 0x2A, ..] = code[index..] {
            if sizes & 0x87 == 0x83 {
                return true;
            }
        }
    }
    false
}

#[test]
fn a_word_with_no_top_bit_converts_as_signed() {
    assert!(converts_signed(u64::MAX >> 1));
    assert!(converts_signed(u32::MAX as u64));
}

#[test]
fn another_word_converts_by_halves() {
    assert!(!converts_signed(u64::MAX));
    assert!(!converts_signed(1 << 63));
}
