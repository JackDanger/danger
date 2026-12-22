// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Large values that are read from, and written to, the same few places. A missing copy shows here.

use crate::dense::Pointer;
use crate::generator::{Generator, WORD};
use crate::types::{Type, TypeId};
use crate::values::place;
use base::ItemId;
use mir::Operand::{Constant, Copy};
use mir::{FunctionRef, Intrinsic, List, Operand, Ordering, Projection, Rvalue, Statement, Ty};

/// A row is five words, and a pair is two rows.
#[derive(Clone, Copy)]
enum Helper {
    /// `fn(*mut Row, Row) -> Row`, which is like `mem::replace` but shuffles the words.
    Exchange,
    /// `fn(Pair) -> Pair`.
    Swap,
    /// `fn(*const Pair) -> Pair`.
    SwapAt,
    /// `fn(Row, Row) -> Pair`.
    Join,
    /// `fn(*mut u64, Row) -> u64`, which writes a word and then reads the row's first.
    Poke,
}

impl Helper {
    fn id(self) -> ItemId {
        ItemId::from_bits(990 + self as u64)
    }
}

impl Generator {
    fn row_types(&mut self) -> (TypeId, TypeId) {
        let word = self.scalar(WORD);
        let row = self.intern(Type::Array(word, 5));
        (row, self.intern(Type::Array(row, 2)))
    }

    pub fn row_functions(&mut self) {
        let ((row, pair), pointer) = (self.row_types(), self.scalar(Ty::NonNull));
        self.begin_item(0, 0);
        self.begin_body(&[pointer, row], row);

        let ty = self.ty(row);
        let (old, mut fields) = (self.load(Copy(0), ty), Vec::new());
        for index in 0..5 {
            let own = self.compute(WORD, Rvalue::Extract(Copy(1), 0, 4 - index));
            self.push(Statement::Store(
                place(Copy(0), ty, &[Projection::Field(0, index)]),
                own,
            ));
            fields.push(self.compute(WORD, Rvalue::Extract(old, 0, (index + 4) % 5)));
        }
        let answer = self.compute(ty, Rvalue::Construct(ty, 0, List::new(&fields)));
        self.end_body(Helper::Exchange.id(), answer);

        let word = self.scalar(WORD);
        self.begin_item(0, 0);
        self.begin_body(&[pointer, row], word);
        self.store(Copy(0), WORD, Constant(WORD, 77));
        let first = self.compute(WORD, Rvalue::Extract(Copy(1), 0, 0));
        self.end_body(Helper::Poke.id(), first);

        self.pair_function(Helper::Swap, &[pair]);
        self.pair_function(Helper::SwapAt, &[pointer]);
        self.pair_function(Helper::Join, &[row, row]);
    }

    fn pair_function(&mut self, helper: Helper, parameters: &[TypeId]) {
        let (row, pair) = self.row_types();
        self.begin_item(0, 0);
        self.begin_body(parameters, pair);

        let (row, pair, mut rows) = (self.ty(row), self.ty(pair), Vec::new());
        for index in [1, 0] {
            rows.push(match helper {
                Helper::Swap => self.compute(row, Rvalue::Extract(Copy(0), 0, index)),
                Helper::SwapAt => self.compute(
                    row,
                    Rvalue::Load(place(Copy(0), pair, &[Projection::Field(0, index)])),
                ),
                _ => Copy(index),
            });
        }
        let answer = self.compute(pair, Rvalue::Construct(pair, 0, List::new(&rows)));
        self.end_body(helper.id(), answer);
    }

    pub fn use_rows(&mut self, depth: u32) {
        let (row, pair) = self.row_types();
        let ty = self.random.pick(&[row, pair, pair]);
        let mut pairs = self.dense.pointers.clone();
        pairs.retain(|it| it.ty == pair);

        if pairs.is_empty() {
            let (first, mir_ty, outer) = (
                self.construct(pair, 0),
                self.ty(pair),
                self.dense.pointers.len(),
            );
            let local = self.open_storage();
            self.store(Copy(local), mir_ty, first);
            self.dense.pointers.push(Pointer {
                local,
                ty: pair,
                may_move: false,
            });
            for _ in 0..1 + self.random.below(4) {
                self.use_rows(depth.saturating_sub(1));
                self.dense_body(depth.saturating_sub(1));
            }

            // The next storage takes this one's bytes.
            let last = self.load(Copy(local), mir_ty);
            self.dense.pointers.truncate(outer);
            self.close_storage(local, mir_ty);
            if self.random.one_in(2) {
                let (other, next) = (
                    self.open_storage(),
                    self.find_local(pair).map_or(first, |it| Copy(it)),
                );
                self.store(Copy(other), mir_ty, next);
                self.close_storage(other, mir_ty);
            }
            let answer = self.call_helper(Helper::Swap, pair, &[last]);
            return self.show(answer, pair);
        }

        let start = Copy(self.random.pick(&pairs).local);
        if self.random.one_in(4) {
            return self.onto_itself(start);
        }

        let value = self.row_source(start, ty, 2);
        if !self.random.one_in(5) {
            self.disturb(start);
            return self.row_sink(start, ty, value);
        }

        let turns = self.dense_constant(Ty::Usize, 2);
        self.open_loop(turns);
        let value = if self.random.one_in(2) {
            value
        } else {
            self.row_source(start, ty, 2)
        };
        self.row_sink(start, ty, value);
        self.disturb(start);
        self.close_loop();
    }

    /// Writes a value over the place that it has just been read from.
    fn onto_itself(&mut self, start: Operand) {
        let (row, pair) = self.row_types();
        let (row_ty, pair_ty, choice) = (self.ty(row), self.ty(pair), self.random.below(4));

        if choice < 2 {
            let (to, from) = (self.inside_pair(start, row), self.inside_pair(start, row));
            let value = self.load(from, row_ty);
            if choice == 0 {
                return self.store(to, row_ty, value);
            }
            let first = self.call(
                WORD,
                FunctionRef::Function(Helper::Poke.id(), List::new(&[])),
                &[from, value],
            );
            return self.print(first);
        }

        let (first, local, turns) = (
            self.row_source(start, pair, 1),
            self.local(pair_ty),
            self.dense_constant(Ty::Usize, 1),
        );
        self.set(local, Rvalue::Operand(first));
        self.open_loop(turns);
        let low = self.compute(row_ty, Rvalue::Extract(Copy(local), 0, 0));
        let high = self.compute(row_ty, Rvalue::Extract(Copy(local), 0, 1));
        if choice == 2 {
            self.set(
                local,
                Rvalue::Construct(pair_ty, 0, List::new(&[high, low])),
            );
        } else {
            self.push(Statement::Call(
                local,
                FunctionRef::Function(Helper::Join.id(), List::new(&[])),
                List::new(&[low, high]),
            ));
        }
        self.close_loop();
        self.show(Copy(local), pair);
    }

    fn call_helper(&mut self, helper: Helper, ty: TypeId, arguments: &[Operand]) -> Operand {
        let (local, callee) = (
            self.destination(ty),
            FunctionRef::Function(helper.id(), List::new(&[])),
        );
        self.push(Statement::Call(local, callee, List::new(arguments)));
        Copy(local)
    }

    /// A row may straddle the pair's two.
    fn inside_pair(&mut self, start: Operand, ty: TypeId) -> Operand {
        if ty == self.row_types().1 {
            return start;
        }
        let bytes = Constant(Ty::Isize, self.random.pick(&[0, 0, 40, 40, 8, 24]));
        self.intrinsic(Ty::NonNull, Intrinsic::Offset, &[start, bytes])
    }

    fn row_source(&mut self, start: Operand, ty: TypeId, depth: u32) -> Operand {
        let ((row, pair), mir_ty) = (self.row_types(), self.ty(ty));
        let choice = self.random.below(if depth == 0 { 2 } else { 6 });

        if choice == 0
            && let Some(local) = self.find_local(ty)
        {
            self.compute(mir_ty, Rvalue::Operand(Copy(local)))
        } else if choice < 2 {
            let from = self.inside_pair(start, ty);
            self.load(from, mir_ty)
        } else if ty == row && choice == 2 {
            let arguments = [
                self.inside_pair(start, row),
                self.row_source(start, row, depth - 1),
            ];
            self.call_helper(Helper::Exchange, row, &arguments)
        } else if ty == row {
            let (whole, index) = (
                self.row_source(start, pair, depth - 1),
                self.random.below(2),
            );
            self.compute(mir_ty, Rvalue::Extract(whole, 0, index))
        } else if choice == 2 {
            let whole = match self.find_local(pair) {
                Some(local) if self.random.one_in(2) => Copy(local),
                _ => self.row_source(start, pair, depth - 1),
            };
            self.call_helper(Helper::Swap, pair, &[whole])
        } else if choice == 3 {
            self.call(
                mir_ty,
                FunctionRef::Function(Helper::SwapAt.id(), List::new(&[])),
                &[start],
            )
        } else {
            let rows = [
                self.row_source(start, row, depth - 1),
                self.row_source(start, row, depth - 1),
            ];
            if choice == 4 {
                self.call_helper(Helper::Join, pair, &rows)
            } else {
                self.compute(mir_ty, Rvalue::Construct(mir_ty, 0, List::new(&rows)))
            }
        }
    }

    fn row_sink(&mut self, start: Operand, ty: TypeId, value: Operand) {
        let mir_ty = self.ty(ty);
        if self.random.one_in(2) {
            let to = self.inside_pair(start, ty);
            self.store(to, mir_ty, value);
            return self.peek(to);
        }

        let local = self.destination(ty);
        self.set(local, Rvalue::Operand(value));
        if self.random.one_in(2) {
            self.show(Copy(local), ty);
        }
    }

    fn peek(&mut self, start: Operand) {
        let word = self.load(start, WORD);
        self.print(word);
    }

    /// Sometimes writes over where a value may have come from.
    fn disturb(&mut self, start: Operand) {
        let (row, pair) = self.row_types();
        let (ty, word) = (
            self.random.pick(&[row, pair]),
            Constant(WORD, self.random.word()),
        );

        match self.random.below(8) {
            0 => self.store(start, WORD, word),
            1 => {
                self.intrinsic(
                    WORD,
                    Intrinsic::Swap(Ordering::SeqCst, WORD),
                    &[start, word],
                );
            }
            2 => {
                let value = self.row_source(start, row, 0);
                self.call_helper(Helper::Exchange, row, &[start, value]);
            }
            3 => {
                let value = self.row_source(start, ty, 1);
                self.row_sink(start, ty, value);
            }
            _ => {}
        }
    }
}
