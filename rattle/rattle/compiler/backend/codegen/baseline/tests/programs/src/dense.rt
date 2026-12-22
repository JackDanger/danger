// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dense functions: few calls, many live values and odd control flow.
//!
//! What they would print goes into a hash in a local, which is printed now and then.

use crate::generator::{Generator, WORD};
use crate::program::Fixed;
use crate::scalars::{INTEGERS, bits_type, is_signed, width};
use crate::types::{Type, TypeId};
use mir::BinaryOp::*;
use mir::Mode::{Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{Format, Intrinsic, List, Local, Operand, Rvalue, Statement, Ty, UnaryOp};

pub const FIRST_DENSE_SEED: u64 = 1_000_000_000;

/// A local that points to an initialized value.
#[derive(Clone, Copy)]
pub struct Pointer {
    pub local: Local,
    pub ty: TypeId,
    /// It may be pointed into any of the pointers before it.
    pub may_move: bool,
}

#[derive(Drop)]
pub struct Dense {
    pub hash: Option<Local>,
    /// It holds a zero that the backend can't see.
    zero: Local,
    /// The types that this function mostly uses.
    pub types: Vec<TypeId>,
    integers: Vec<Ty>,
    pub pointers: Vec<Pointer>,
    /// A flag, and a local that has a value only once the flag is set.
    guarded: Vec<(Local, Local, TypeId)>,
    /// Whether an exit may go to each enclosing block or loop.
    targets: Vec<bool>,
    /// How rare calls, and each group of statements, are.
    pub call_odds: u32,
    weights: [u32; 4],
    left: u32,
}

impl Dense {
    pub fn new() -> Dense {
        Dense {
            hash: None,
            zero: 0,
            types: Vec::new(),
            integers: Vec::new(),
            pointers: Vec::new(),
            guarded: Vec::new(),
            targets: Vec::new(),
            call_odds: 1,
            weights: [1; 4],
            left: 0,
        }
    }
}

impl Generator {
    /// Writes all of a body but its last `Return`, and gives the operand for that.
    pub fn dense_function(&mut self) -> Operand {
        self.dense.types.clear();
        self.dense.integers.clear();
        self.dense.guarded.clear();
        self.dense.call_odds = self.random.pick(&[1, 3, 10, 1000]);
        self.dense.left = self.random.pick(&[3, 8, 20, 50, 120]);
        for group in 0..4 {
            self.dense.weights[group] = self.random.pick(&[0, 1, 2, 5]) + (group == 0) as u32;
        }

        let zero = self.compute(Ty::NonNull, Rvalue::StaticPointer(Fixed::Zero.id()));
        let (hash, Copy(zero)) = (self.local(WORD), self.load(zero, WORD)) else {
            panic!("it is a local")
        };
        self.set(hash, Rvalue::Operand(Constant(WORD, 1)));
        self.dense.zero = zero;
        self.dense.hash = Some(hash);

        for _ in 0..1 + self.random.below(3) {
            let (integer, other) = (self.random.pick(&INTEGERS), self.any_type());
            let id = self.scalar(integer);
            self.dense.integers.push(integer);
            self.dense.types.extend_from_slice(&[id, other]);
        }
        for _ in 0..self.random.pick(&[0u32, 0, 2, 6, 16, 70]) {
            let float = Ty::MaybeNan(self.any_format());
            let ty = if self.random.one_in(3) {
                self.scalar(float)
            } else {
                self.common_type()
            };
            self.add_local(ty);
        }
        for _ in 0..self.random.below(3) {
            let ty = self.common_type();
            let mir_ty = self.ty(ty);
            let (flag, local) = (self.local(Ty::Bool), self.local(mir_ty));
            self.set(flag, Rvalue::Operand(Constant(Ty::Bool, 0)));
            self.dense.guarded.push((flag, local, ty));
        }

        if self.random.one_in(10) {
            self.intrinsic(Ty::Unit, Intrinsic::Fence, &[]);
        }
        while self.dense.left > 0 {
            self.dense_statement(4);
        }
        let value = self.dense_result();
        self.dense.hash = None;
        value
    }

    fn dense_result(&mut self) -> Operand {
        let odds = self.random.pick(&[1, 1, 2, 8]);
        self.show_from(0, odds);
        self.flush();
        self.value(self.result)
    }

    fn show_from(&mut self, first: usize, odds: u32) {
        for index in first..self.assigned.len() {
            let (local, ty) = self.assigned[index];
            if self.random.one_in(odds) {
                self.show(Copy(local), ty);
            }
        }
    }

    pub fn set(&mut self, local: Local, rvalue: Rvalue<'_>) {
        self.push(Statement::Assign(local, rvalue));
    }

    pub fn assign_any(&mut self, ty: TypeId, rvalue: Rvalue<'_>) {
        let local = self.destination(ty);
        self.set(local, rvalue);
    }

    pub fn assign_scalar(&mut self, ty: Ty, rvalue: Rvalue<'_>) {
        let id = self.scalar(ty);
        self.assign_any(id, rvalue);
    }

    fn add_local(&mut self, ty: TypeId) {
        let (value, mir_ty) = (self.value(ty), self.ty(ty));
        let local = self.local(mir_ty);
        self.set(local, Rvalue::Operand(value));
        self.assigned.push((local, ty));
    }

    pub fn common_type(&mut self) -> TypeId {
        self.random.pick(&self.dense.types)
    }

    pub fn common_integer(&mut self) -> Ty {
        if self.random.one_in(6) {
            self.random.pick(&INTEGERS)
        } else {
            self.random.pick(&self.dense.integers)
        }
    }

    fn any_format(&mut self) -> Format {
        self.random.pick(&[Format::Binary32, Format::Binary64])
    }

    pub fn add_to_hash(&mut self, hash: Local, word: Operand) {
        self.set(
            hash,
            Rvalue::Binary(Mul(Wrapping), WORD, Copy(hash), Constant(WORD, 1_000_003)),
        );
        self.set(hash, Rvalue::Binary(Add(Wrapping), WORD, word, Copy(hash)));
    }

    /// A function with no other call stores the hash, so that it can be a leaf.
    fn flush(&mut self) {
        let hash = self.dense.hash.take().expect("the function is dense");
        if self.dense.call_odds > 10 {
            let total = self.compute(Ty::NonNull, Rvalue::StaticPointer(Fixed::Checksum.id()));
            let old = self.load(total, WORD);
            let new = self.binary(Add(Wrapping), WORD, old, Copy(hash));
            self.store(total, WORD, new);
        } else {
            self.print(Copy(hash));
        }
        self.dense.hash = Some(hash);
    }

    /// A constant, which the backend mostly can't see.
    pub fn dense_constant(&mut self, ty: Ty, bits: u64) -> Operand {
        if ty == Ty::Unit || self.random.one_in(3) {
            return Constant(ty, bits);
        }
        let bits = if ty == Ty::Bool { 4 * bits } else { bits };
        let word = self.binary(BitXor, WORD, Copy(self.dense.zero), Constant(WORD, bits));
        self.scalar_from(word, ty)
    }

    pub fn input(&mut self, ty: Ty) -> Operand {
        let id = self.scalar(ty);
        match self.find_local(id) {
            Some(local) if !self.random.one_in(3) => Copy(local),
            _ if self.random.one_in(2) => Constant(ty, self.bits(ty)),
            _ => self.operand(ty),
        }
    }

    pub fn dense_statement(&mut self, depth: u32) {
        self.dense.left = self.dense.left.saturating_sub(1);
        let [scalars, values, memory, control] = self.dense.weights;
        let choice = self
            .random
            .below(2 * scalars + values + memory + if depth > 0 { control + 1 } else { 0 });

        if self.random.one_in(6 * self.dense.call_odds) {
            if self.random.one_in(2) {
                self.flush()
            } else {
                self.call_a_function()
            }
        } else if self.prefers_large && self.dense.call_odds <= 10 && self.random.one_in(2) {
            self.use_rows(depth);
        } else if choice < 2 * scalars {
            self.dense_scalar();
        } else if choice < 2 * scalars + values {
            self.dense_value(depth);
        } else if choice < 2 * scalars + values + memory {
            self.dense_memory(depth);
        } else {
            self.dense_control(depth - 1);
        }
    }

    /// Fills a body that is open.
    pub fn dense_body(&mut self, depth: u32) {
        let (first, pointers) = (self.assigned.len(), self.dense.pointers.len());
        for _ in 0..self.random.below(6).min(self.dense.left) {
            self.dense_statement(depth);
        }
        self.show_from(first, 1 + self.dense.left % 2);
        self.dense.pointers.truncate(pointers);
    }

    pub fn dense_arm(&mut self, depth: u32) -> mir::BodyBuf {
        self.open();
        if !self.random.one_in(5) {
            self.dense_body(depth);
        }

        let count = self.dense.targets.len();
        if count > 0 && self.random.one_in(3) {
            let exit = self.random.below(count as u32);
            if self.dense.targets[count - 1 - exit as usize] {
                self.push(Statement::Exit(exit));
            }
            if self.random.one_in(8) {
                self.dense_body(depth);
            }
        } else if self.random.one_in(30) {
            let value = self.dense_result();
            self.push(Statement::Return(value));
        }
        self.close()
    }

    fn dense_test(&mut self) -> Operand {
        if self.random.one_in(4) {
            return self.input(Ty::Bool);
        }
        let (integer, format) = (self.common_integer(), self.any_format());
        let ty = self.random.pick(&[
            integer,
            integer,
            integer,
            integer,
            Ty::Bool,
            Ty::MaybeNan(format),
            Ty::Float(format),
        ]);
        let (left, right, op) = (
            self.input(ty),
            self.input(ty),
            self.random.pick(&[Eq, Ne, Lt, Le, Gt, Ge]),
        );
        self.binary(op, ty, left, right)
    }

    /// A number below `count`, which differs from one turn of a loop to the next.
    pub fn varying(&mut self, count: u64) -> Operand {
        let hash = self.dense.hash.expect("the function is dense");
        self.add_to_hash(hash, Copy(self.dense.zero));
        let high = self.binary(Shr(Strict), WORD, Copy(hash), Constant(WORD, 17));
        let high = self.compute(Ty::Usize, Rvalue::Cast(WORD, Ty::Usize, high));
        self.binary(Rem(Strict), Ty::Usize, high, Constant(Ty::Usize, count))
    }

    fn dense_control(&mut self, depth: u32) {
        match self.random.below(12) {
            0..=3 => {
                let condition = if self.random.one_in(3) {
                    let bit = self.varying(2);
                    self.binary(Eq, Ty::Usize, bit, Constant(Ty::Usize, 0))
                } else {
                    self.dense_test()
                };
                let (on_true, on_false) = (self.dense_arm(depth), self.dense_arm(depth));
                self.push(Statement::Cond(
                    condition,
                    on_true.as_body(),
                    on_false.as_body(),
                ));
            }
            4 => self.dense_switch(depth),
            5 => {
                self.dense.targets.push(true);
                let body = self.dense_arm(depth);
                self.dense.targets.pop();
                self.push(Statement::Block(body.as_body()));
            }
            6 => self.never_taken(depth),
            7 | 8 => self.use_guarded(),
            _ => self.dense_loop(depth),
        }
    }

    fn never_taken(&mut self, depth: u32) {
        let is_first = self.random.one_in(2);
        let condition = self.binary(
            if is_first { Ne } else { Eq },
            WORD,
            Copy(self.dense.zero),
            Constant(WORD, 0),
        );
        self.open();
        if self.random.one_in(2) {
            self.dense_body(depth);
        }
        match self.random.below(4) {
            0 => self.push(Statement::Abort(mir::AbortKind::UserAbort)),
            1 => self.push(Statement::Loop(mir::Body::empty())),
            _ => self.push(Statement::Unreachable),
        }

        let (never, always) = (self.close(), self.dense_arm(depth));
        if is_first {
            self.push(Statement::Cond(
                condition,
                never.as_body(),
                always.as_body(),
            ));
        } else {
            self.push(Statement::Cond(
                condition,
                always.as_body(),
                never.as_body(),
            ));
        }
    }

    /// The value may come from an earlier turn of a loop.
    fn use_guarded(&mut self) {
        if self.dense.guarded.is_empty() {
            return;
        }
        let (flag, local, ty) = self.random.pick(&self.dense.guarded);
        if self.random.one_in(2) {
            let value = self.value(ty);
            self.set(local, Rvalue::Operand(value));
            return self.set(flag, Rvalue::Operand(Constant(Ty::Bool, 1)));
        }
        self.open();
        self.show(Copy(local), ty);
        self.close_if(Copy(flag));
    }

    fn dense_switch(&mut self, depth: u32) {
        let mut ty = self.common_integer();
        let (mut key, bits) = (self.input(ty), self.bits(ty));
        match self.random.below(4) {
            0 => key = self.dense_constant(ty, bits),
            1 => key = self.binary(BitAnd, ty, key, Constant(ty, 3)),
            2 => {
                ty = Ty::Usize;
                key = self.varying(4);
            }
            _ => {}
        }

        let mut arms = Vec::new();
        for _ in 0..self.random.below(4) {
            let mut own = Vec::new();
            for _ in 0..self.random.below(4) {
                own.push(if self.random.one_in(4) {
                    bits as u128
                } else {
                    self.random.below(4) as u128
                });
            }
            arms.push((own, self.dense_arm(depth)));
        }
        let otherwise = self.dense_arm(depth);
        self.switch(key, arms, otherwise);
    }

    /// Nothing may go round before the test, which is anywhere in the body.
    fn dense_loop(&mut self, depth: u32) {
        let (ty, count) = (self.common_integer(), self.random.below(4) as u64);
        let (left, start) = (self.local(ty), self.dense_constant(ty, count));
        self.set(left, Rvalue::Operand(start));

        self.open();
        self.open();
        self.dense.targets.extend_from_slice(&[true, false]);
        if self.random.one_in(3) {
            self.dense_body(depth);
        }
        let is_done = self.binary(Eq, ty, Copy(left), Constant(ty, 0));
        self.open();
        self.push(Statement::Exit(1));
        self.close_if(is_done);
        self.set(
            left,
            Rvalue::Binary(Sub(Strict), ty, Copy(left), Constant(ty, 1)),
        );

        self.dense.targets.pop();
        self.dense.targets.push(true);
        self.dense_body(depth);
        self.dense.targets.truncate(self.dense.targets.len() - 2);

        let body = self.close();
        self.push(Statement::Loop(body.as_body()));
        let block = self.close();
        self.push(Statement::Block(block.as_body()));
    }

    fn dense_scalar(&mut self) {
        match self.random.below(8) {
            0 => {
                let (left, right) = (self.dense_test(), self.input(Ty::Bool));
                let op = self.random.pick(&[BitAnd, BitOr, BitXor, Eq, Lt]);
                match self.random.below(4) {
                    0 => self.assign_scalar(Ty::Bool, Rvalue::Unary(UnaryOp::Not, Ty::Bool, left)),
                    1 => self.assign_scalar(Ty::Bool, Rvalue::Binary(op, Ty::Bool, left, right)),
                    2 => self.assign_scalar(Ty::Bool, Rvalue::Operand(left)),
                    _ => {
                        let ty = self.common_integer();
                        self.assign_scalar(ty, Rvalue::Cast(Ty::Bool, ty, left));
                    }
                }
            }
            1 | 2 => self.dense_float(),
            _ => self.dense_integer(),
        }
    }

    fn dense_integer(&mut self) {
        let (ty, other) = (self.common_integer(), self.common_integer());
        let (mut left, mut right) = (self.input(ty), self.input(ty));
        let largest = u64::MAX >> (64 - width(ty) + is_signed(ty) as u32);

        let op = match self.random.below(14) {
            0 => return self.assign_scalar(ty, Rvalue::Operand(left)),
            1 => return self.assign_scalar(ty, Rvalue::Unary(UnaryOp::Not, ty, left)),
            2 | 3 => return self.assign_scalar(other, Rvalue::TruncatingCast(ty, other, left)),
            4 if is_signed(ty) => {
                let odd = self.binary(BitOr, ty, left, Constant(ty, 1));
                return self.assign_scalar(ty, Rvalue::Unary(UnaryOp::Neg, ty, odd));
            }
            5 | 6 => {
                let amount = self.input(other);
                right = self.binary(BitAnd, other, amount, Constant(other, width(ty) as u64 - 1));
                self.random.pick(&[Shl(Strict), Shr(Strict)])
            }
            7 | 8 => {
                right = if self.random.one_in(2) {
                    let shift = self.random.below(width(ty));
                    Constant(ty, ((self.bits(ty) & largest) >> shift).max(1))
                } else {
                    let positive = self.binary(BitAnd, ty, right, Constant(ty, largest));
                    self.binary(BitOr, ty, positive, Constant(ty, 1))
                };
                self.random.pick(&[Div(Strict), Rem(Strict)])
            }
            9 => {
                let half = Constant(ty, width(ty) as u64 / 2);
                right = self.binary(Shr(Strict), ty, right, half);
                left = self.binary(Shr(Strict), ty, left, half);
                left = self.binary(BitOr, ty, left, right);
                self.random.pick(&[Add(Strict), Sub(Strict), Mul(Strict)])
            }
            _ => self.random.pick(&[
                Add(Wrapping),
                Sub(Wrapping),
                Mul(Wrapping),
                BitXor,
                BitOr,
                BitAnd,
            ]),
        };
        self.assign_scalar(ty, Rvalue::Binary(op, ty, left, right));
    }

    fn dense_float(&mut self) {
        let (format, other, integer) = (
            self.any_format(),
            Ty::MaybeNan(self.any_format()),
            self.common_integer(),
        );
        let (ty, plain, bits) = (Ty::MaybeNan(format), Ty::Float(format), bits_type(format));
        let (left, right) = (self.input(ty), self.input(ty));

        match self.random.below(12) {
            0 => {
                let op =
                    self.random
                        .pick(&[UnaryOp::Sqrt(Strict), UnaryOp::Neg, UnaryOp::Abs(Strict)]);
                self.assign_scalar(ty, Rvalue::Unary(op, ty, left));
            }
            1 => self.assign_scalar(other, Rvalue::RoundingCast(Strict, ty, other, left)),
            2 => {
                let value = self.input(integer);
                let float =
                    self.compute(plain, Rvalue::RoundingCast(Strict, integer, plain, value));
                self.assign_scalar(ty, Rvalue::RoundingCast(Strict, plain, ty, float));
            }
            3 => self.float_to_integer(format, integer),
            4 => {
                let value = self.input(bits);
                self.assign_scalar(plain, Rvalue::BitCast(bits, plain, value));
            }
            5 => {
                let value = self.input(plain);
                self.assign_scalar(bits, Rvalue::BitCast(plain, bits, value));
            }
            6 => self.assign_scalar(ty, Rvalue::Operand(left)),
            _ => {
                let op = self
                    .random
                    .pick(&[Add(Strict), Sub(Strict), Mul(Strict), Div(Strict)]);
                self.assign_scalar(ty, Rvalue::Binary(op, ty, left, right));
            }
        }
    }

    /// Every NaN counts as nothing.
    pub fn print_unless_nan(&mut self, value: Operand, format: Format) {
        let is_nan = self.compute(
            Ty::Bool,
            Rvalue::Unary(UnaryOp::IsNan, Ty::MaybeNan(format), value),
        );
        self.open();
        let float = self.compute(Ty::Float(format), Rvalue::ChooseBits(format, value));
        self.print_scalar(float, Ty::Float(format));
        let body = self.close();
        self.push(Statement::Cond(is_nan, mir::Body::empty(), body.as_body()));
    }

    fn dense_value(&mut self, depth: u32) {
        let ty = self.common_type();
        let (value, mir_ty) = (self.value(ty), self.ty(ty));

        match (self.random.below(5), self.view(ty)) {
            (0, Type::Array(element, _)) => {
                let element = self.value(element);
                self.assign_any(
                    ty,
                    Rvalue::Intrinsic(Intrinsic::Repeat(mir_ty), List::new(&[element])),
                );
            }
            (1 | 2, Type::Named(..) | Type::Array(..)) => {
                let variant = self.compute(crate::values::VARIANT, Rvalue::VariantOf(value));
                let mut arms = Vec::new();
                for own in self.used_variants(ty) {
                    self.open();
                    let (fields, first) = (self.fields(ty, own), self.assigned.len());
                    for index in 0..fields.len().min(4) {
                        self.assign_any(fields[index], Rvalue::Extract(value, own, index as u32));
                    }
                    self.show_from(first, 1);
                    self.dense_body(depth.saturating_sub(1));
                    arms.push((vec![own as u128], self.close()));
                }
                self.exhaustive_switch(variant, arms);
            }
            _ => self.assign_any(ty, Rvalue::Operand(value)),
        }
    }
}
