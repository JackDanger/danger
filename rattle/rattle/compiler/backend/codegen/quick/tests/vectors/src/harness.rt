// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls each subject on several inputs. It hashes what a subject returns and leaves in memory, and
//! compares that with the interpreter's hash.

use crate::writer::{BYTE, WORD, Writer};
use base::ItemId;
use interpreter::{Options, Outcome};
use mir::BinaryOp::{BitAnd, BitOr, BitXor, Ne, Shr};
use mir::Mode::Strict;
use mir::Operand::{Constant, Copy};
use mir::{
    IntTy, Intrinsic, List, Operand, PackedDeclaration, PackedFunction, Rvalue, SystemCall, Ty,
};
use test_programs::{Fixed, Program, interpret};

const LINE: Ty = Ty::Int(IntTy::U16);

/// A letter and a line break, in the order of their addresses.
const YES: u64 = 0x0A79;

const NO: u64 = 0x0A6E;

const FILL: u64 = 900;

const DIGEST: u64 = 901;

const FIRST_HELPER: u64 = 1000;

const FIRST_SUBJECT: u64 = 2000;

/// The helpers before this one are always inlined.
pub const NEVER_INLINED: u64 = 100;

/// The size of the data, which is aligned to 16 bytes.
const WORDS: u64 = 28;

/// The bits that a word shares with the one that is 32 bytes before it, the bits that aren't fixed,
/// and what is flipped then.
const INPUTS: [(u64, u64, u64); 10] = [
    (0, !0, 0),
    (!0, !0, 0),
    (0xFFFF_FFFF_0000_0000, !0, 0),
    (0x0000_0000_FFFF_FFFF, !0, 0),
    (0xFF00_FF00_FF00_FF00, !0, 0),
    (0xFFFF_0000_0000_FFFF, 0x8383_8383_8383_8383, 0),
    (0, 0x8181_8181_8181_8181, 0),
    (0, 0x8181_8181_8181_8181, 0x7F7F_7F7F_7F7F_7F7F),
    (0, 0x8000_0001_8000_0001, 0x7FFF_FFFF_FFFF_FFFF),
    (0, 0x8000_0000_0000_0001, 0),
];

/// Each subject takes a pointer to the data and a word, and gives a word.
#[derive(Drop)]
pub struct Group {
    pub name: String,
    pub subjects: Vec<(String, PackedFunction)>,
    pub helpers: Vec<(ItemId, PackedFunction)>,
    /// Helpers that count as subjects if they are declined.
    pub wanted: Vec<ItemId>,
    pub declarations: Vec<(ItemId, PackedDeclaration)>,
}

impl Group {
    pub fn new(name: &str) -> Group {
        Group {
            name: String::from(name),
            subjects: Vec::new(),
            helpers: Vec::new(),
            wanted: Vec::new(),
            declarations: Vec::new(),
        }
    }

    pub fn add(&mut self, name: &str, subject: Subject, value: Operand) {
        let function = subject.w.finish(WORD, value);
        self.subjects.push((String::from(name), function));
    }

    /// It prints `y` if every hash is right. Otherwise its status says which one is first wrong.
    pub fn checked(&self) -> Option<Program> {
        let run = interpret(&self.program(None), &Options::new());
        if !matches!(run.outcome(), Outcome::Returned(_)) {
            eprintln!("{}: {}", self.name, run);
            return None;
        }
        let mut hashes = Vec::new();
        for bytes in run.stdout().chunks(8) {
            let mut word = 0u64;
            for &byte in bytes.iter().rev() {
                word = word << 8 | byte as u64;
            }
            hashes.push(word);
        }
        Some(self.program(Some(&hashes)))
    }

    fn program(&self, expected: Option<&[u64]>) -> Program {
        let mut functions = vec![
            (Fixed::Main.id(), self.main(expected)),
            (ItemId::from_bits(FILL), fill()),
            (ItemId::from_bits(DIGEST), digest()),
        ];
        for (id, function) in &self.helpers {
            functions.push((*id, function.clone()));
        }
        for index in 0..self.subjects.len() {
            functions.push((subject_id(index), self.subjects[index].1.clone()));
        }
        Program {
            functions,
            declarations: self.declarations.clone(),
        }
    }

    fn main(&self, expected: Option<&[u64]>) -> PackedFunction {
        let mut w = Writer::new(0);
        let pair = w.simd(WORD, 2);
        let data_type = w.array(pair, WORDS as u32 / 2);
        let status = w.variable(BYTE, Constant(BYTE, 0));
        let (line, data) = (w.open_storage(), w.open_storage());

        for index in (0..self.subjects.len()).rev() {
            let mut hash = Constant(WORD, 0);
            for round in 0..INPUTS.len() {
                let (shared, free, flipped) = INPUTS[round];
                let arguments = [
                    Copy(data),
                    Constant(WORD, (100 * index + round) as u64),
                    Constant(WORD, shared),
                    Constant(WORD, free),
                    Constant(WORD, flipped),
                ];
                let word = w.call(WORD, ItemId::from_bits(FILL), &arguments);
                let result = w.call(WORD, subject_id(index), &[Copy(data), word]);
                hash = w.call(WORD, ItemId::from_bits(DIGEST), &[Copy(data), hash, result]);
            }
            if let Some(hashes) = expected {
                let wanted = Constant(WORD, hashes[hashes.len() - 1 - index]);
                let differs = w.test(Ne, WORD, hash, wanted);
                w.open();
                w.assign(status, Constant(BYTE, index as u64 + 1));
                w.close_if(differs);
            } else {
                w.store(Copy(line), 0, WORD, hash);
                write(&mut w, Copy(line), 8);
            }
        }
        w.close_storage(data, data_type);

        if expected.is_some() {
            w.store(Copy(line), 0, LINE, Constant(LINE, YES));
            let failed = w.test(Ne, BYTE, Copy(status), Constant(BYTE, 0));
            w.open();
            w.store(Copy(line), 0, LINE, Constant(LINE, NO));
            w.close_if(failed);
            write(&mut w, Copy(line), 2);
        }
        w.close_storage(line, WORD);
        w.finish(BYTE, Copy(status))
    }
}

#[derive(Drop)]
pub struct Subject {
    pub w: Writer,
    pub data: Operand,
    pub word: Operand,
}

impl Subject {
    pub fn new() -> Subject {
        let mut w = Writer::new(0);
        let (data, word) = (w.parameter(Ty::NonNull), w.parameter(WORD));
        Subject { w, data, word }
    }
}

pub fn helper_id(index: u64) -> ItemId {
    ItemId::from_bits(FIRST_HELPER + index)
}

pub fn subject_id(index: usize) -> ItemId {
    ItemId::from_bits(FIRST_SUBJECT + index as u64)
}

/// The functions below the first are left to the simplest backend.
#[derive(Clone, Copy)]
pub struct Tested {
    pub first: u64,
    pub first_called: u64,
}

impl Tested {
    pub const OF_GROUP: Tested = Tested {
        first: FIRST_HELPER,
        first_called: FIRST_HELPER + NEVER_INLINED,
    };

    pub fn has(self, id: ItemId) -> bool {
        id.to_bits() >= self.first
    }

    pub fn is_inlined(self, id: ItemId) -> bool {
        self.has(id) && id.to_bits() < self.first_called
    }
}

/// A function of the data and two words.
pub fn outside() -> ItemId {
    ItemId::from_bits(DIGEST)
}

fn write(w: &mut Writer, from: Operand, count: u64) {
    let operands = [Constant(Ty::Usize, 1), from, Constant(Ty::Usize, count)];
    let name = Intrinsic::SystemCall(SystemCall::new(b"write"));
    w.compute(Ty::Isize, Rvalue::Intrinsic(name, List::new(&operands)));
}

/// Gives one of the words.
fn fill() -> PackedFunction {
    let mut w = Writer::new(0);
    let (data, seed) = (w.parameter(Ty::NonNull), w.parameter(WORD));
    let (shared, free, flipped) = (w.parameter(WORD), w.parameter(WORD), w.parameter(WORD));
    let apart = w.binary(BitXor, WORD, shared, Constant(WORD, !0));

    let (mut hash, mut words) = (seed, Vec::new());
    for index in 0..WORDS {
        hash = w.mix(hash, Constant(WORD, index + 1));
        let high = w.binary(Shr(Strict), WORD, hash, Constant(WORD, 32));
        let stirred = w.binary(BitXor, WORD, hash, high);
        let narrowed = w.binary(BitAnd, WORD, stirred, free);
        let mut word = w.binary(BitXor, WORD, narrowed, flipped);
        if index >= 4 {
            let old = w.binary(BitAnd, WORD, words[index as usize - 4], shared);
            let new = w.binary(BitAnd, WORD, word, apart);
            word = w.binary(BitOr, WORD, old, new);
        }
        w.store(data, 8 * index, WORD, word);
        words.push(word);
    }
    w.finish(WORD, words[1])
}

fn digest() -> PackedFunction {
    let mut w = Writer::new(0);
    let (data, old, result) = (
        w.parameter(Ty::NonNull),
        w.parameter(WORD),
        w.parameter(WORD),
    );
    let mut hash = w.mix(old, result);
    for index in 0..WORDS {
        let word = w.load(data, 8 * index, WORD);
        hash = w.mix(hash, word);
    }
    w.finish(WORD, hash)
}
