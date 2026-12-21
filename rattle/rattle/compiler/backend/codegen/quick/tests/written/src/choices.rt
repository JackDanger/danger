// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that chooses between words, bytes, floats, constants and pointers.

use crate::writer::{FLOAT, WORD, Writer, at};
use base::ItemId;
use mir::BinaryOp::{BitOr, Ne};
use mir::Operand::{Constant, Copy};
use mir::{BodyBuf, FunctionRef, IntTy, List, PackedFunction, Rvalue, Statement, Ty};
use test_programs::{Fixed, Program};

const BYTE: Ty = Ty::Int(IntTy::I8);

const SUBJECT: u64 = 2000;

/// More than there are registers.
const MANY: u64 = 20;

/// The second is the bits of a NaN.
const WORDS: (u64, u64) = (0x0123_4567_89AB_CD81, 0x7FF8_0000_0000_1234);

fn subject() -> PackedFunction {
    let mut w = Writer {
        locals: vec![Ty::Bool, WORD, WORD, Ty::NonNull, Ty::NonNull, WORD],
        body: BodyBuf::new(),
    };
    let (flag, first, second) = (Copy(0), Copy(1), Copy(2));
    w.body.push(&Statement::Store(at(Copy(3), WORD), first));
    w.body.push(&Statement::Store(at(Copy(4), WORD), second));
    let pointer = w.select(Ty::NonNull, flag, Copy(3), Copy(4));
    w.body
        .push(&Statement::Assign(5, Rvalue::Load(at(pointer, WORD))));
    w.enclose(4);
    w.enclose(3);

    let bytes = [first, second].map(|it| w.compute(BYTE, Rvalue::TruncatingCast(WORD, BYTE, it)));
    let byte = w.select(BYTE, flag, bytes[0], bytes[1]);
    let floats = [first, second].map(|it| w.compute(FLOAT, Rvalue::BitCast(WORD, FLOAT, it)));
    let float = w.select(FLOAT, flag, floats[0], floats[1]);
    let mut chosen = vec![
        Copy(5),
        w.compute(WORD, Rvalue::TruncatingCast(BYTE, WORD, byte)),
        w.compute(WORD, Rvalue::BitCast(FLOAT, WORD, float)),
        w.select(WORD, flag, Constant(WORD, 0), Constant(WORD, 7)),
        w.select(WORD, flag, Constant(WORD, 7), Constant(WORD, 0)),
        w.select(WORD, Constant(Ty::Bool, 1), first, second),
    ];
    for index in 0..MANY {
        let more = w.add(first, Constant(WORD, index));
        chosen.push(w.select(WORD, flag, more, second));
    }

    let mut sum = Constant(WORD, 0);
    for &it in chosen.iter().rev() {
        let twice = w.add(sum, sum);
        sum = w.add(twice, it);
    }
    w.finish(3, WORD, sum)
}

fn expected(flag: bool) -> u64 {
    let (first, second) = WORDS;
    let word = if flag { first } else { second };
    let (zero, seven) = if flag { (0, 7) } else { (7, 0) };
    let extended = if word & 0x80 == 0 {
        word & 0xFF
    } else {
        word | !0xFF
    };
    let mut chosen = vec![word, extended, word, zero, seven, first];
    for index in 0..MANY {
        chosen.push(if flag { first + index } else { second });
    }
    let mut sum = 0u64;
    for &it in chosen.iter().rev() {
        sum = sum.wrapping_add(sum).wrapping_add(it);
    }
    sum
}

/// It prints `y` if both sums are right.
fn main_function() -> PackedFunction {
    let mut w = Writer {
        locals: vec![Ty::NonNull, WORD, WORD],
        body: BodyBuf::new(),
    };
    let mut differs = Constant(Ty::Bool, 0);
    for flag in [false, true] {
        let arguments = [
            Constant(Ty::Bool, flag as u64),
            Constant(WORD, WORDS.0),
            Constant(WORD, WORDS.1),
        ];
        let callee = FunctionRef::Function(ItemId::from_bits(SUBJECT), List::new(&[]));
        let sum = 1 + flag as u32;
        w.body
            .push(&Statement::Call(sum, callee, List::new(&arguments)));
        let wanted = Constant(WORD, expected(flag));
        let wrong = w.compute(Ty::Bool, Rvalue::Binary(Ne, WORD, Copy(sum), wanted));
        differs = w.compute(Ty::Bool, Rvalue::Binary(BitOr, Ty::Bool, differs, wrong));
    }

    w.report(differs)
}

pub fn program() -> Program {
    Program {
        functions: vec![
            (Fixed::Main.id(), main_function()),
            (ItemId::from_bits(SUBJECT), subject()),
        ],
        declarations: Vec::new(),
    }
}
