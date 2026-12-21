// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Atomics, statics, pages, threads, and storage of unusual kinds.

use crate::generator::{Generator, WORD};
use crate::program::Fixed;
use crate::scalars::INTEGERS;
use crate::types::Type;
use crate::values::{VARIANT, place};
use mir::BinaryOp::{Add, BitAnd, BitNand, BitOr, BitXor, Max, Min, Sub};
use mir::Mode::Wrapping;
use mir::Operand::Constant;
use mir::Ordering::{AcquireRelease, SeqCst};
use mir::{
    BinaryOp, FunctionRef, GenericArg, Intrinsic, List, Mode, Operand, Projection, Rvalue,
    Statement, Term, Ty,
};

/// The words in an array that is too large for a fixed place in a frame.
const HUGE_LENGTH: u64 = 8_200;

impl Generator {
    pub fn use_memory(&mut self) {
        let choices = if self.is_generic { 24 } else { 15 };

        match self.random.below(choices) {
            0..=6 => self.atomics(),
            7..=9 => self.use_statics(),
            10..=11 => self.counter(),
            12 => self.far_field(),
            13..=14 => self.pages(),
            15..=16 => self.thread(),
            17..=19 => self.uninitialized(),
            20..=22 => self.over_aligned(),
            _ => self.huge(),
        }
    }

    pub fn print_misalignment(&mut self, pointer: Operand, ty: Ty) {
        let address = self.intrinsic(Ty::Usize, Intrinsic::Addr, &[pointer]);
        let align = self.compute(Ty::Usize, Rvalue::AlignOf(ty));
        let remainder = self.binary(BinaryOp::Rem(Mode::Strict), Ty::Usize, address, align);
        self.print_scalar(remainder, Ty::Usize);
    }

    /// Updates the middle element of an array, so that an access that is too wide shows.
    fn atomics(&mut self) {
        let is_integer = !self.random.one_in(4);
        let ty = if is_integer {
            self.random.pick(&INTEGERS)
        } else {
            self.random.pick(&[Ty::Bool, Ty::RawPointer])
        };

        let element = self.scalar(ty);
        let array = self.intern(Type::Array(element, 3));
        let (initial, array_ty) = (self.value(array), self.ty(array));

        let local = self.open_storage();
        self.store(Operand::Copy(local), array_ty, initial);
        let middle = self.compute(
            Ty::NonNull,
            Rvalue::AddressOf(place(Operand::Copy(local), array_ty, &[Projection::Field(0, 1)])),
        );

        for _ in 0..3 {
            let order = self.random.pick(&[AcquireRelease, SeqCst]);
            let op = self.random.pick(&[
                Add(Wrapping),
                Sub(Wrapping),
                BitAnd,
                BitOr,
                BitXor,
                BitNand,
                Min(Mode::Strict),
                Max(Mode::Strict),
            ]);
            let value = self.operand(ty);
            let current = self.intrinsic(ty, Intrinsic::AtomicLoad(order, ty), &[middle]);

            let old = match self.random.below(5) {
                0 => self.intrinsic(ty, Intrinsic::Swap(order, ty), &[middle, value]),
                1 if is_integer => self.intrinsic(
                    ty,
                    Intrinsic::Fetch(op, order, ty),
                    &[middle, value],
                ),
                2 | 3 => {
                    let expected = if self.random.one_in(2) {
                        current
                    } else {
                        self.operand(ty)
                    };
                    self.intrinsic(
                        ty,
                        Intrinsic::CompareExchange(order, ty),
                        &[middle, expected, value],
                    )
                }
                _ => {
                    self.intrinsic(
                        Ty::Unit,
                        Intrinsic::AtomicStore(order, ty),
                        &[middle, value],
                    );
                    self.intrinsic(Ty::Unit, Intrinsic::Fence, &[]);
                    current
                }
            };
            self.print_scalar(old, ty);
        }

        let all = self.load(Operand::Copy(local), array_ty);
        self.show(all, array);
        self.close_storage(local, array_ty);
    }

    /// An address that is too far from its pointer for an instruction's offset.
    fn far_field(&mut self) {
        let row = Ty::Term(self.add_term(Term::FixedArray(WORD, 1 << 28)));
        let ty = Ty::Term(self.add_term(Term::FixedArray(row, 8)));
        let path = [
            Projection::Field(0, self.random.below(8)),
            Projection::Field(0, self.random.integer(28) as u32),
        ];

        let address = self.compute(
            Ty::RawPointer,
            Rvalue::AddressOf(place(Constant(Ty::RawPointer, 8), ty, &path)),
        );
        self.print_scalar(address, Ty::RawPointer);
    }

    fn counter(&mut self) {
        let pointer = if self.random.one_in(2) {
            Rvalue::StaticPointer(Fixed::Counter.id())
        } else {
            Rvalue::ThreadLocalPointer(Fixed::LocalCounter.id())
        };
        let pointer = self.compute(Ty::NonNull, pointer);
        self.add_at(pointer);
    }

    pub fn add_at(&mut self, pointer: Operand) {
        let (old, amount) = (self.load(pointer, WORD), self.operand(WORD));
        let new = self.binary(BinaryOp::Add(Mode::Wrapping), WORD, old, amount);

        self.store(pointer, WORD, new);
        self.print(new);
    }

    fn pages(&mut self) {
        let size = Constant(Ty::Usize, 4096);
        let pages = self.intrinsic(Ty::RawPointer, Intrinsic::MapPages, &[size]);
        self.add_at(pages);

        let address = self.intrinsic(Ty::Usize, Intrinsic::ExposeProvenance, &[pages]);
        let again = self.intrinsic(Ty::RawPointer, Intrinsic::WithExposedProvenance, &[address]);
        self.add_at(again);

        self.intrinsic(Ty::Unit, Intrinsic::UnmapPages, &[pages, size]);
    }

    /// Starts the worker and waits for it. The flag's page stays mapped, as the worker outlives this.
    fn thread(&mut self) {
        let flag = self.intrinsic(
            Ty::RawPointer,
            Intrinsic::MapPages,
            &[Constant(Ty::Usize, 4096)],
        );

        // Nothing can wake this, so it has to time out.
        self.intrinsic(
            Ty::Unit,
            Intrinsic::Wait,
            &[flag, Constant(VARIANT, 0), Constant(WORD, 1_000)],
        );

        let ty = self.any_type();
        let generic_args = self.generic_args(&[ty]);

        let worker = self.compute(
            Ty::NonNull,
            Rvalue::FunctionPointer(FunctionRef::Function(
                Fixed::Worker.id(),
                List::new(&generic_args),
            )),
        );
        let stack_size = [0, 0x10_0000, 0x10_0001][self.locals.len() % 3];
        let operands = [worker, flag, Constant(WORD, stack_size)];
        let has_started = self.intrinsic(Ty::Bool, Intrinsic::Spawn, &operands);

        self.open_loop(Constant(Ty::Usize, u64::MAX));
        let state = self.intrinsic(
            VARIANT,
            Intrinsic::AtomicLoad(AcquireRelease, VARIANT),
            &[flag],
        );
        let is_done = self.binary(BinaryOp::Ne, VARIANT, state, Constant(VARIANT, 0));
        self.open();
        self.push(Statement::Exit(1));
        self.close_if(is_done);

        let operands = [flag, Constant(VARIANT, 0), Constant(WORD, 1_000_000)];
        let count = 2 + self.random.below(2) as usize;
        self.intrinsic(Ty::Unit, Intrinsic::Wait, &operands[..count]);
        self.close_loop();

        self.print_scalar(has_started, Ty::Bool);
    }

    /// Moves uninitialized bytes around. Nothing can read them, so only a crash would show.
    fn uninitialized(&mut self) {
        let inner = self.any_type();
        let ty = self.intern(Type::Uninit(inner));
        let term = self.term(ty);

        // A constant of an open type can't be an argument.
        let mut value = Constant(Ty::Term(term), 0);
        if self.generic_count > 0 || self.random.one_in(2) {
            value = self.compute(Ty::Term(term), Rvalue::Operand(value));
        }
        self.call(
            Ty::Term(term),
            FunctionRef::Function(Fixed::Identity.id(), List::new(&[GenericArg::Known(term)])),
            &[value],
        );
    }

    fn over_aligned(&mut self) {
        let (lane, count) = (self.random.pick(&INTEGERS), self.random.pick(&[1, 2, 4, 8]));
        let ty = Ty::Term(self.add_term(Term::FixedSimd(lane, count)));

        let mut lanes = Vec::new();
        for _ in 0..count {
            lanes.push(self.operand(lane));
        }
        let vector = self.compute(ty, Rvalue::Construct(ty, 0, List::new(&lanes)));

        let local = self.open_storage();
        self.print_misalignment(Operand::Copy(local), ty);
        self.store(Operand::Copy(local), ty, vector);

        let (loaded, index) = (
            self.load(Operand::Copy(local), ty),
            self.random.below(count),
        );
        let value = self.compute(lane, Rvalue::Extract(loaded, 0, index));
        self.print_scalar(value, lane);
        self.close_storage(local, ty);
    }

    /// Enters and leaves huge storage so often that the stack overflows unless each is freed.
    fn huge(&mut self) {
        let ty = Ty::Term(self.add_term(Term::FixedArray(WORD, HUGE_LENGTH)));
        let index = self.open_loop(Constant(Ty::Usize, 160));
        let last = Constant(Ty::Usize, HUGE_LENGTH - 1);

        let local = self.open_storage();
        let word = self.compute(WORD, Rvalue::Cast(Ty::Usize, WORD, index));
        self.push(Statement::Store(
            place(Operand::Copy(local), ty, &[Projection::Element(last)]),
            word,
        ));
        if self.random.one_in(2) {
            self.push(Statement::Exit(0));
        }
        self.close_storage(local, ty);
        self.close_loop();

        // Then one goes through a local.
        let bytes = Ty::Term(self.add_term(Term::MaybeUninit(ty)));
        let (from, to) = (self.open_storage(), self.open_storage());
        let word = self.operand(WORD);
        self.push(Statement::Store(
            place(Operand::Copy(from), ty, &[Projection::Element(last)]),
            word,
        ));

        let whole = self.load(Operand::Copy(from), bytes);
        self.store(Operand::Copy(to), bytes, whole);
        let copied = self.compute(
            WORD,
            Rvalue::Load(place(Operand::Copy(to), ty, &[Projection::Element(last)])),
        );
        self.print(copied);

        self.close_storage(to, ty);
        self.close_storage(from, ty);
    }
}
