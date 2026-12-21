// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Recursions that are as deep as the stack allows, so that a frame can't grow unseen.

use crate::generator::{Generator, WORD};
use crate::program::{Fixed, Program, function_id};
use crate::types::Type;
use crate::values::place;
use limits::DEFAULT_STACK_BYTES;
use mir::BinaryOp::{Add, BitAnd, BitXor, Eq, Mul, Shr, Sub};
use mir::Mode::{Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    FunctionRef, GenericArg, IntTy, List, Local, Operand, Projection, Rvalue, Statement, Ty,
};

/// What takes room in the frame.
#[derive(Clone, Copy)]
pub enum Descent {
    /// More words outlast the call than there are registers.
    Words,
    /// Storage that is open during the call, but can live in registers.
    Promoted,
    /// Storage that the callee reads, in either of two scopes that can share their room.
    Lent,
    /// An array that is passed and returned.
    ByValue,
    /// A long array that goes through a chain of calls.
    Chained,
    /// Values of a type that is a parameter.
    Generic,
}

impl Descent {
    pub fn name(self) -> &'static str {
        match self {
            Descent::Words => "deep-words",
            Descent::Promoted => "deep-promoted",
            Descent::Lent => "deep-lent",
            Descent::ByValue => "deep-by-value",
            Descent::Chained => "deep-chained",
            Descent::Generic => "deep-generic",
        }
    }
}

const LIVE_WORDS: u32 = 12;

const ROW_LENGTH: u32 = 8;

const LONG_ROW_LENGTH: u32 = 16;

const LINKS: u32 = 8;

/// A page for the callers of the recursion.
const SPARE_BYTES: u64 = 4096;

pub fn recursion(shape: Descent, most_frame_bytes: u64) -> Program {
    let room = DEFAULT_STACK_BYTES - SPARE_BYTES;
    let depth = Constant(WORD, room / most_frame_bytes);

    let mut generator = Generator::new(0);
    generator.fixed_items();
    match shape {
        Descent::Words => generator.descend_with_words(depth),
        Descent::Promoted => generator.descend_with_promoted(depth),
        Descent::Lent => generator.descend_with_lent(depth),
        Descent::ByValue => generator.descend_by_value(depth),
        Descent::Chained => generator.descend_through_chain(depth),
        Descent::Generic => generator.descend_generically(depth),
    }
    let byte = Ty::Int(IntTy::U8);
    generator.end_body(Fixed::Main.id(), Constant(byte, 0));

    std::mem::replace(
        &mut generator.program,
        Program {
            functions: Vec::new(),
            declarations: Vec::new(),
        },
    )
}

fn descend<'a>(generic_args: &'a [GenericArg]) -> FunctionRef<'a> {
    FunctionRef::Function(function_id(0), List::new(generic_args))
}

/// Each of these defines the function, whose first parameter is the depth left, and begins `main`.
impl Generator {
    fn descend_with_words(&mut self, depth: Operand) {
        let word = self.scalar(WORD);
        self.begin_item(0, 0);
        self.begin_body(&[word, word], word);
        let left = self.return_at_bottom(Copy(1));

        let words = self.words_from(Copy(1), LIVE_WORDS);
        let last = words[words.len() - 1];
        let result = self.call(WORD, descend(&[]), &[left, last]);
        let result = self.stir_all(result, &words);
        self.end_body(function_id(0), result);

        self.begin_main();
        let result = self.call(WORD, descend(&[]), &[depth, Constant(WORD, 1)]);
        self.print(result);
    }

    fn descend_with_promoted(&mut self, depth: Operand) {
        let word = self.scalar(WORD);
        self.begin_item(0, 0);
        self.begin_body(&[word, word], word);
        let left = self.return_at_bottom(Copy(1));

        let (row_ty, row) = (self.row_ty(), self.open_storage());
        self.fill(Copy(row), Copy(1));
        let mut read = Vec::new();
        for index in (0..ROW_LENGTH).rev() {
            read.push(self.word_at(Copy(row), index));
        }
        let folded = self.stir_all(Copy(0), &read);
        let result = self.call(WORD, descend(&[]), &[left, folded]);
        let first = self.word_at(Copy(row), 0);
        let result = self.stir(result, first);
        self.close_storage(row, row_ty);
        self.end_body(function_id(0), result);

        self.begin_main();
        let result = self.call(WORD, descend(&[]), &[depth, Constant(WORD, 1)]);
        self.print(result);
    }

    fn descend_with_lent(&mut self, depth: Operand) {
        let (word, pointer) = (self.scalar(WORD), self.scalar(Ty::NonNull));
        self.begin_item(0, 0);
        self.begin_body(&[word, pointer], word);
        let lent = self.word_at(Copy(1), 3);
        let left = self.return_at_bottom(lent);

        let (result, is_even) = (self.local(WORD), self.is_even(Copy(0)));
        self.open();
        self.lend_row(result, left, lent, 5);
        let even = self.close();
        self.open();
        self.lend_row(result, left, lent, 6);
        let odd = self.close();
        self.push(Statement::Cond(is_even, even.as_body(), odd.as_body()));
        self.end_body(function_id(0), Copy(result));

        self.begin_main();
        let result = self.local(WORD);
        self.lend_row(result, depth, Constant(WORD, 1), 0);
        self.print(Copy(result));
    }

    /// Reads this element after the call.
    fn lend_row(&mut self, into: Local, depth: Operand, seed: Operand, index: u32) {
        let (row_ty, row) = (self.row_ty(), self.open_storage());
        self.fill(Copy(row), seed);
        let returned = self.call(WORD, descend(&[]), &[depth, Copy(row)]);
        let kept = self.word_at(Copy(row), index);
        let mixed = self.stir(returned, kept);
        self.push(Statement::Assign(into, Rvalue::Operand(mixed)));
        self.close_storage(row, row_ty);
    }

    fn descend_by_value(&mut self, depth: Operand) {
        let word = self.scalar(WORD);
        let row = self.intern(Type::Array(word, ROW_LENGTH));
        self.begin_item(0, 0);
        self.begin_body(&[word, row], row);
        let left = self.return_at_bottom(Copy(1));

        let row_ty = self.row_ty();
        let last = self.compute(WORD, Rvalue::Extract(Copy(1), 0, ROW_LENGTH - 1));
        let passed = self.row_from(last);
        let returned = self.call(row_ty, descend(&[]), &[left, passed]);
        let mut mixed = Vec::new();
        for index in 0..ROW_LENGTH {
            let old = self.compute(WORD, Rvalue::Extract(Copy(1), 0, index));
            let new = self.compute(WORD, Rvalue::Extract(returned, 0, ROW_LENGTH - 1 - index));
            mixed.push(self.stir(old, new));
        }
        let result = self.compute(row_ty, Rvalue::Construct(row_ty, 0, List::new(&mixed)));
        self.end_body(function_id(0), result);

        self.begin_main();
        let (row_ty, first) = (self.row_ty(), self.row_from(Constant(WORD, 1)));
        let result = self.call(row_ty, descend(&[]), &[depth, first]);
        self.print_row(result);
    }

    fn descend_through_chain(&mut self, depth: Operand) {
        let word = self.scalar(WORD);
        let row = self.intern(Type::Array(word, LONG_ROW_LENGTH));
        self.begin_item(0, 0);
        self.begin_body(&[word, row], row);
        let left = self.return_at_bottom(Copy(1));

        let row_ty = self.ty(row);
        let mut returned = self.call(row_ty, descend(&[]), &[left, Copy(1)]);
        for _ in 0..LINKS {
            let zero = self.binary(Shr(Strict), WORD, left, Constant(WORD, 40));
            returned = self.call(row_ty, descend(&[]), &[zero, returned]);
        }
        let last = self.compute(WORD, Rvalue::Extract(returned, 0, LONG_ROW_LENGTH - 1));
        let words = self.words_from(last, LONG_ROW_LENGTH);
        let result = self.compute(row_ty, Rvalue::Construct(row_ty, 0, List::new(&words)));
        self.end_body(function_id(0), result);

        self.begin_main();
        let (row_ty, words) = (
            self.ty(row),
            self.words_from(Constant(WORD, 1), LONG_ROW_LENGTH),
        );
        let first = self.compute(row_ty, Rvalue::Construct(row_ty, 0, List::new(&words)));
        let result = self.call(row_ty, descend(&[]), &[depth, first]);
        self.print_row(result);
    }

    fn descend_generically(&mut self, depth: Operand) {
        let (word, parameter) = (self.scalar(WORD), self.intern(Type::Parameter(0)));
        self.begin_item(0, 1);
        self.begin_body(&[word, parameter, parameter], parameter);
        let left = self.return_at_bottom(Copy(1));

        let own = [GenericArg::Known(0)];
        let returned = self.call(Ty::Term(0), descend(&own), &[left, Copy(2), Copy(1)]);
        let counter = self.compute(Ty::NonNull, Rvalue::StaticPointer(Fixed::Counter.id()));
        let count = self.load(counter, WORD);
        let count = self.stir(count, Copy(0));
        self.store(counter, WORD, count);
        let is_even = self.is_even(count);
        self.open();
        self.push(Statement::Return(Copy(2)));
        self.close_if(is_even);
        self.end_body(function_id(0), returned);

        self.begin_main();
        let row = self.intern(Type::Array(word, ROW_LENGTH));
        let (row_ty, rows) = (self.row_ty(), [GenericArg::Known(self.term(row))]);
        let first = self.row_from(Constant(WORD, 1));
        let second = self.row_from(Constant(WORD, 2));
        let result = self.call(row_ty, descend(&rows), &[depth, first, second]);
        self.print_row(result);
        let counter = self.compute(Ty::NonNull, Rvalue::StaticPointer(Fixed::Counter.id()));
        let count = self.load(counter, WORD);
        self.print(count);
    }

    fn begin_main(&mut self) {
        let status = self.scalar(Ty::Int(IntTy::U8));
        self.begin_item(0, 0);
        self.begin_body(&[], status);
    }

    /// Otherwise it gives the depth for the next call.
    fn return_at_bottom(&mut self, value: Operand) -> Operand {
        let is_bottom = self.binary(Eq, WORD, Copy(0), Constant(WORD, 0));
        self.open();
        self.push(Statement::Return(value));
        self.close_if(is_bottom);
        self.binary(Sub(Strict), WORD, Copy(0), Constant(WORD, 1))
    }

    fn is_even(&mut self, word: Operand) -> Operand {
        let bit = self.binary(BitAnd, WORD, word, Constant(WORD, 1));
        self.binary(Eq, WORD, bit, Constant(WORD, 0))
    }

    /// Each is made from the one before.
    fn words_from(&mut self, seed: Operand, count: u32) -> Vec<Operand> {
        let (mut words, mut word) = (Vec::new(), seed);
        for index in 0..count {
            word = self.stir(word, Constant(WORD, index as u64));
            words.push(word);
        }
        words
    }

    /// Like `mix`, but with no rotation.
    fn stir(&mut self, hash: Operand, word: Operand) -> Operand {
        let high = self.binary(Shr(Strict), WORD, hash, Constant(WORD, 29));
        let folded = self.binary(BitXor, WORD, hash, high);
        let sum = self.binary(Add(Wrapping), WORD, folded, word);
        self.binary(
            Mul(Wrapping),
            WORD,
            sum,
            Constant(WORD, 0x9E37_79B9_7F4A_7C15),
        )
    }

    fn stir_all(&mut self, mut hash: Operand, words: &[Operand]) -> Operand {
        for &word in words {
            hash = self.stir(hash, word);
        }
        hash
    }

    fn row_ty(&mut self) -> Ty {
        let word = self.scalar(WORD);
        let row = self.intern(Type::Array(word, ROW_LENGTH));
        self.ty(row)
    }

    fn row_from(&mut self, seed: Operand) -> Operand {
        let (row_ty, words) = (self.row_ty(), self.words_from(seed, ROW_LENGTH));
        self.compute(row_ty, Rvalue::Construct(row_ty, 0, List::new(&words)))
    }

    fn fill(&mut self, row: Operand, seed: Operand) {
        let (row_ty, words) = (self.row_ty(), self.words_from(seed, ROW_LENGTH));
        for index in 0..words.len() {
            let at = [Projection::Element(Constant(Ty::Usize, index as u64))];
            self.push(Statement::Store(place(row, row_ty, &at), words[index]));
        }
    }

    fn word_at(&mut self, row: Operand, index: u32) -> Operand {
        let (row_ty, at) = (
            self.row_ty(),
            [Projection::Element(Constant(Ty::Usize, index as u64))],
        );
        self.compute(WORD, Rvalue::Load(place(row, row_ty, &at)))
    }

    fn print_row(&mut self, row: Operand) {
        for index in 0..ROW_LENGTH {
            let word = self.compute(WORD, Rvalue::Extract(row, 0, index));
            self.print(word);
        }
    }
}
