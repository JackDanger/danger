// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, List, PackedFunction, Place, Projection, Rvalue,
    Statement, Term, Ty,
};
use o3_worker::Worker;
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

/// `sub rsp, imm32`
const TAKES_FRAME: [u8; 3] = [0x48, 0x81, 0xEC];

/// `lea rax, [rsp + disp32]`
const AIMS_BELOW: [u8; 4] = [0x48, 0x8D, 0x84, 0x24];

fn element(index: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(4),
        ty: Ty::Term(0),
        projections: List::new(index),
    }
}

/// It stores its third argument in an array of words at one index, and loads at another.
fn with_array(words: u64) -> PackedFunction {
    let (to, from) = (
        [Projection::Element(Copy(0))],
        [Projection::Element(Copy(1))],
    );
    let (mut inner, mut body) = (BodyBuf::new(), BodyBuf::new());
    inner.push(&Statement::Store(element(&to), Copy(2)));
    inner.push(&Statement::Assign(3, Rvalue::Load(element(&from))));
    body.push_storage(4, Ty::Term(0), &mut inner);
    body.push(&Statement::Return(Copy(3)));

    let terms = [Term::FixedArray(WORD, words)];
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::new(&terms),
        },
        parameters: List::new(&[Ty::Usize, Ty::Usize, WORD]),
        result: WORD,
        variables: List::new(&[WORD, Ty::NonNull]),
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

fn code(words: u64) -> Vec<u8> {
    let mut worker = Worker::fresh().expect("there is room");
    code_of(&mut worker, &with_array(words))
}

#[test]
fn a_small_frame_is_taken_at_once() {
    assert!(code(100).starts_with(&TAKES_FRAME));
}

#[test]
fn a_large_frame_is_checked_first() {
    assert!(code(8192).starts_with(&AIMS_BELOW));
}

/// The check is three instructions of 17 bytes, and nothing else comes with the size.
#[test]
fn a_large_frame_takes_one_step() {
    let mut worker = Worker::fresh().expect("there is room");
    let checked = code_of(&mut worker, &with_array(100))
        .len()
        .wrapping_add(17);
    assert_eq!(code_of(&mut worker, &with_array(1000)).len(), checked);
    assert_eq!(code_of(&mut worker, &with_array(1 << 20)).len(), checked);
}
