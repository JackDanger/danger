// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over arrays, for the vectorizer and the other loop passes, and recursion that can be a loop.

use crate::generator::{Callee, Generator, WORD};
use crate::program::function_id;
use crate::scalars::{INTEGERS, bits_type, is_signed, width};
use crate::values::place;
use mir::BinaryOp::*;
use mir::Mode::{AnyNan, Saturating, Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Format, FunctionRef, IntTy, List, Local, Operand, Projection, Rvalue, Statement,
    Term, Ty, UnaryOp,
};

/// Room for any array of the longest loop, at the largest offset and stride.
const BUFFER_WORDS: u64 = 160;

/// An array somewhere in the kernel's one buffer, so that it may overlap another.
#[derive(Clone, Copy)]
struct Array {
    start: Operand,
    element: Ty,
    stride: u64,
    is_reversed: bool,
}

/// What a loop's body can use.
#[derive(Drop)]
struct Kernel {
    arrays: Vec<Array>,
    /// Locals that one turn hands to the next, or never assigns.
    carried: Vec<(Local, Ty)>,
    count: Operand,
    index: Operand,
    is_plain: bool,
}

impl Generator {
    pub fn kernel(&mut self) {
        let ty = Ty::Term(self.add_term(Term::FixedArray(WORD, BUFFER_WORDS)));
        let buffer = self.open_storage();
        let seed = self.random.word();
        self.scan(Copy(buffer), Constant(WORD, seed), true);

        // The vectorizer takes few loops that aren't plain.
        let is_plain = self.random.one_in(2);
        let usual = self.random.pick(&INTEGERS);
        let turns = self.random.pick(&[3, 9, 18, 40, 70, 150]);
        let count = self.random.below(turns) as u64;
        let mut kernel = Kernel {
            arrays: Vec::new(),
            carried: Vec::new(),
            count: if is_plain {
                self.hidden(Ty::Usize, count)
            } else {
                self.maybe_hidden(Ty::Usize, count)
            },
            is_plain,
            index: Constant(Ty::Usize, 0),
        };
        for _ in 0..3 {
            let ty = self.usually(usual);
            let mut array = self.array_within(Copy(buffer), ty, count);
            if is_plain && array.stride > 0 {
                array.stride = 1;
            }
            kernel.arrays.push(array);

            let (ty, bits) = (self.usually(usual), self.random.word());
            let first = self.maybe_hidden(ty, bits >> (64 - width(ty)));
            kernel.carried.push((self.variable(ty, first), ty));
        }

        let is_nested = self.random.one_in(5);
        if is_nested {
            let rounds = self.maybe_hidden(Ty::Usize, 2);
            self.open_loop(rounds);
        }
        self.inner_loop(&mut kernel);
        if is_nested {
            self.close_loop();
        }

        for &(local, ty) in &kernel.carried {
            self.print_scalar(Copy(local), ty);
        }
        let checksum = self.scan(Copy(buffer), Constant(WORD, 0), false);
        self.print(checksum);
        self.close_storage(buffer, ty);
    }

    fn usually(&mut self, ty: Ty) -> Ty {
        if self.random.one_in(4) {
            self.random.pick(&INTEGERS)
        } else {
            ty
        }
    }

    fn variable(&mut self, ty: Ty, value: Operand) -> Local {
        let local = self.local(ty);
        self.assign(local, value);
        local
    }

    fn assign(&mut self, local: Local, value: Operand) {
        self.push(Statement::Assign(local, Rvalue::Operand(value)));
    }

    /// Hashes the buffer, or fills it with hashes.
    fn scan(&mut self, buffer: Operand, seed: Operand, fills: bool) -> Operand {
        let hash = self.variable(WORD, seed);
        let index = self.open_loop(Constant(Ty::Usize, BUFFER_WORDS));
        let pointer = self.further(buffer, WORD, index);

        let word = if fills {
            Constant(WORD, 1)
        } else {
            self.load(pointer, WORD)
        };
        let mixed = self.mix(Copy(hash), word);
        self.assign(hash, mixed);
        if fills {
            self.store(pointer, WORD, mixed);
        }
        self.close_loop();
        Copy(hash)
    }

    fn further(&mut self, start: Operand, element: Ty, count: Operand) -> Operand {
        self.compute(
            Ty::NonNull,
            Rvalue::AddressOf(place(start, element, &[Projection::Further(count)])),
        )
    }

    fn array_within(&mut self, buffer: Operand, element: Ty, count: u64) -> Array {
        let room = BUFFER_WORDS * 64 / width(element) as u64;
        let wanted = self.random.pick(&[1, 1, 1, 1, 1, 1, 0, 2, 3, 4]);
        let stride = if wanted * count + 4 < room { wanted } else { 1 };

        // Arrays that start close together overlap by a few elements.
        let free = room - stride * count - 3;
        let offset =
            self.random.word() % self.random.pick(&[free, free, free.min(40), free.min(4)]);
        let offset = self.maybe_hidden(Ty::Usize, offset);
        let start = self.further(buffer, element, offset);

        Array {
            start: self.maybe_black_box(start, Ty::NonNull),
            element,
            stride,
            is_reversed: self.random.one_in(10),
        }
    }

    /// Counts up or down.
    fn inner_loop(&mut self, kernel: &mut Kernel) {
        let (zero, one) = (Constant(Ty::Usize, 0), Constant(Ty::Usize, 1));
        let counts_down = self.random.one_in(5);
        let counter = self.variable(Ty::Usize, if counts_down { kernel.count } else { zero });
        kernel.index = Copy(counter);

        self.open();
        self.open();
        let (test, end) = if counts_down {
            (Eq, zero)
        } else {
            (self.random.pick(&[Ge, Ge, Eq]), kernel.count)
        };
        let is_done = self.binary(test, Ty::Usize, Copy(counter), end);
        self.break_if(is_done);

        if counts_down {
            self.push(Statement::Assign(
                counter,
                Rvalue::Binary(Sub(Strict), Ty::Usize, Copy(counter), one),
            ));
        }
        for _ in 0..=self.random.below(if kernel.is_plain { 1 } else { 3 }) {
            self.turn_statement(kernel);
        }
        if self.random.one_in(10) {
            let byte = self.expression(kernel, Ty::Int(IntTy::U8), 1);
            let is_found = self.binary(
                Lt,
                Ty::Int(IntTy::U8),
                byte,
                Constant(Ty::Int(IntTy::U8), 8),
            );
            self.break_if(is_found);
        }
        if !counts_down {
            self.push(Statement::Assign(
                counter,
                Rvalue::Binary(Add(Strict), Ty::Usize, Copy(counter), one),
            ));
        }

        self.exits += 2;
        self.close_loop();
    }

    fn break_if(&mut self, condition: Operand) {
        self.open();
        self.push(Statement::Exit(1));
        self.close_if(condition);
    }

    fn turn_statement(&mut self, kernel: &Kernel) {
        let (depths, choices) = if kernel.is_plain { (3, 9) } else { (4, 12) };
        let depth = self.random.below(depths);

        match self.random.below(choices) {
            0..=5 => {
                let array = self.random.pick(&kernel.arrays);
                let value = self.expression(kernel, array.element, depth);
                let pointer = self.element(kernel, array);
                self.store(pointer, array.element, value);
            }
            6..=9 => {
                let (local, ty) = self.random.pick(&kernel.carried[1..]);
                let op = self.random.pick(&[
                    Add(Wrapping),
                    Add(Wrapping),
                    Sub(Wrapping),
                    Mul(Wrapping),
                    BitAnd,
                    BitOr,
                    BitXor,
                    Min(Strict),
                    Max(Strict),
                ]);
                let value = self.expression(kernel, ty, depth);
                self.push(Statement::Assign(
                    local,
                    Rvalue::Binary(op, ty, Copy(local), value),
                ));
            }
            10 => {
                let (local, ty) = kernel.carried[0];
                let value = self.expression(kernel, ty, depth);
                self.assign(local, value);
            }
            _ => {
                let condition = self.condition(kernel, 1);
                self.open();
                self.turn_statement(kernel);
                self.close_if(condition);
            }
        }
    }

    fn element(&mut self, kernel: &Kernel, array: Array) -> Operand {
        let turn = if array.is_reversed {
            self.binary(Sub(Strict), Ty::Usize, kernel.count, kernel.index)
        } else {
            kernel.index
        };
        let scaled = self.binary(
            Mul(Strict),
            Ty::Usize,
            turn,
            Constant(Ty::Usize, array.stride),
        );
        let neighbor = self.random.pick(&[0, 0, 0, 1, 2]);
        let position = self.binary(
            Add(Strict),
            Ty::Usize,
            scaled,
            Constant(Ty::Usize, neighbor),
        );
        self.further(array.start, array.element, position)
    }

    fn condition(&mut self, kernel: &Kernel, depth: u32) -> Operand {
        let ty = self.random.pick(&kernel.arrays).element;
        let op = self.random.pick(&[Eq, Ne, Lt, Le, Gt, Ge]);
        self.combine(kernel, op, ty, depth)
    }

    fn combine(&mut self, kernel: &Kernel, op: BinaryOp, ty: Ty, depth: u32) -> Operand {
        let left = self.expression(kernel, ty, depth - 1);
        let rest = self.random.below(depth);
        let right = self.expression(kernel, ty, rest);
        self.binary(op, ty, left, right)
    }

    fn leaf(&mut self, kernel: &Kernel) -> (Operand, Ty) {
        match self.random.below(12) {
            0 => (kernel.index, Ty::Usize),
            1 | 2 => (Copy(kernel.carried[0].0), kernel.carried[0].1),
            3 => (Constant(WORD, self.random.below(16) as u64), WORD),
            4 => (Constant(WORD, self.random.integer(64)), WORD),
            _ => {
                let array = self.random.pick(&kernel.arrays);
                let pointer = self.element(kernel, array);
                (self.load(pointer, array.element), array.element)
            }
        }
    }

    fn expression(&mut self, kernel: &Kernel, ty: Ty, depth: u32) -> Operand {
        if depth == 0 {
            let (value, from) = self.leaf(kernel);
            return self.compute(ty, Rvalue::TruncatingCast(from, ty, value));
        }

        let other = self.random.pick(&INTEGERS);
        match self.random.below(16) {
            0..=5 => {
                let mode = self
                    .random
                    .pick(&[Wrapping, Wrapping, Wrapping, Saturating]);
                let op = self.random.pick(&[
                    Add(mode),
                    Sub(mode),
                    Mul(Wrapping),
                    BitAnd,
                    BitOr,
                    BitXor,
                    Min(Strict),
                    Max(Strict),
                ]);
                self.combine(kernel, op, ty, depth)
            }
            6..=8 => {
                let op = self.random.pick(&[
                    Shl(Strict),
                    Shr(Strict),
                    Shr(Strict),
                    RotateLeft,
                    Div(Strict),
                    Rem(Strict),
                ]);
                let amount = 1 + self.random.below(width(ty) - 1) as u64;
                let value = self.expression(kernel, ty, depth - 1);
                self.binary(op, ty, value, Constant(ty, amount))
            }
            9 => {
                let magnitude = if is_signed(ty) {
                    UnaryOp::Abs(Wrapping)
                } else {
                    UnaryOp::LeadingZeros
                };
                let op = self.random.pick(&[
                    UnaryOp::Not,
                    UnaryOp::CountOnes,
                    UnaryOp::SwapBytes,
                    magnitude,
                ]);
                let value = self.expression(kernel, ty, depth - 1);
                self.compute(ty, Rvalue::Unary(op, ty, value))
            }
            10 => {
                let value = self.expression(kernel, other, depth - 1);
                self.compute(ty, Rvalue::SaturatingCast(other, ty, value))
            }
            11 => {
                let value = self.expression(kernel, other, depth - 1);
                self.compute(ty, Rvalue::TruncatingCast(other, ty, value))
            }
            12 => {
                let condition = self.condition(kernel, depth);
                let usual = self.expression(kernel, ty, 0);
                let chosen = self.variable(ty, usual);
                self.open();
                let value = self.expression(kernel, ty, depth - 1);
                self.assign(chosen, value);
                self.close_if(condition);
                Copy(chosen)
            }
            13 => {
                let condition = self.condition(kernel, depth);
                self.compute(ty, Rvalue::Cast(Ty::Bool, ty, condition))
            }
            14 => self.exact_arithmetic(kernel, ty, depth),
            _ => self.float_arithmetic(kernel, ty),
        }
    }

    /// A sum or product that can't overflow, which the optimizer is told.
    fn exact_arithmetic(&mut self, kernel: &Kernel, ty: Ty, depth: u32) -> Operand {
        let half = Constant(ty, width(ty) as u64 / 2);
        let (left, right) = (
            self.expression(kernel, ty, depth - 1),
            self.expression(kernel, ty, 0),
        );
        let (left, right) = (
            self.binary(Shr(Strict), ty, left, half),
            self.binary(Shr(Strict), ty, right, half),
        );
        let op = self.random.pick(&[Add(Strict), Mul(Strict)]);
        self.binary(op, ty, left, right)
    }

    fn float_arithmetic(&mut self, kernel: &Kernel, ty: Ty) -> Operand {
        let format = if width(ty) == 64 {
            Format::Binary64
        } else {
            Format::Binary32
        };
        let (float, bits) = (Ty::Float(format), bits_type(format));
        let (left, right) = (
            self.float_leaf(kernel, format),
            self.float_leaf(kernel, format),
        );
        let op = self
            .random
            .pick(&[Add(AnyNan), Sub(AnyNan), Mul(AnyNan), Div(AnyNan)]);
        let value = self.binary(op, float, left, right);

        if self.random.one_in(3) {
            return self.compute(ty, Rvalue::SaturatingCast(float, ty, value));
        }
        let canonical = self.compute(float, Rvalue::Unary(UnaryOp::Canonical, float, value));
        let pattern = self.compute(bits, Rvalue::BitCast(float, bits, canonical));
        self.compute(ty, Rvalue::TruncatingCast(bits, ty, pattern))
    }

    fn float_leaf(&mut self, kernel: &Kernel, format: Format) -> Operand {
        let (float, bits) = (Ty::Float(format), bits_type(format));
        match self.random.below(4) {
            0 => Constant(float, self.random.float(format)),
            1 => {
                let (value, from) = self.leaf(kernel);
                self.compute(float, Rvalue::RoundingCast(Strict, from, float, value))
            }
            _ => {
                let pattern = self.expression(kernel, bits, 0);
                self.compute(float, Rvalue::BitCast(bits, float, pattern))
            }
        }
    }

    /// Defines a function that ends by calling itself on its shuffled parameters, and perhaps
    /// combining the result with a number. The low bits of its first parameter count down.
    pub fn recursive_function(&mut self) {
        let id = function_id(self.callees.len() as u32);
        self.begin_item(0, 0);

        let ty = self.random.pick(&INTEGERS);
        let integer = self.scalar(ty);
        let result = if self.random.one_in(3) {
            self.any_type()
        } else {
            integer
        };
        let mut parameters = vec![self.scalar(WORD), result, integer];
        for _ in 0..self.random.pick(&[0, 1, 2, 7]) {
            parameters.push(self.random.pick(&[result, integer]));
        }

        self.begin_body(&parameters, result);
        let left = self.binary(BitAnd, WORD, Copy(0), Constant(WORD, 15));
        let is_done = self.binary(Eq, WORD, left, Constant(WORD, 0));
        self.open();
        self.push(Statement::Return(Copy(1)));
        self.close_if(is_done);

        self.push(Statement::Assign(
            2,
            Rvalue::Binary(Add(Wrapping), ty, Copy(2), Constant(ty, 38)),
        ));
        let mut arguments = vec![self.binary(Sub(Strict), WORD, Copy(0), Constant(WORD, 1))];
        for &parameter in &parameters[1..] {
            arguments.push(Copy(
                self.find_local(parameter)
                    .expect("a parameter has the type"),
            ));
        }

        let mir_result = self.ty(result);
        let mut value = self.call(
            mir_result,
            FunctionRef::Function(id, List::new(&[])),
            &arguments,
        );
        if result == integer && !self.random.one_in(3) {
            let op = self
                .random
                .pick(&[Add(Wrapping), Mul(Wrapping), BitXor, Sub(Wrapping)]);
            value = self.binary(op, ty, Copy(2), value);
        }

        self.end_body(id, value);
        self.callees.push(Callee {
            id,
            type_count: 0,
            parameters,
            result,
            labels: 0,
        });
    }
}
