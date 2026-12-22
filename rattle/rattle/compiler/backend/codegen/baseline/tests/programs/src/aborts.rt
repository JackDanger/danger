// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ways in which a program may end early. Each has to be a trap, and not a segmentation fault.

use crate::generator::{Generator, WORD};
use crate::program::Fixed;
use mir::AbortKind::*;
use mir::Operand::Constant;
use mir::{FunctionRef, Intrinsic, List, Operand, Statement, Term, Ty};

impl Generator {
    pub fn maybe_abort(&mut self) {
        match self.random.below(12) {
            0 => {
                let kind = self.random.pick(&[
                    UserAbort,
                    StackOverflow,
                    HeapOverflow,
                    TypeOverflow,
                    TableOverflow,
                ]);
                self.push(Statement::Abort(kind));
            }
            1 | 2 => self.call_overflow(),
            3 | 4 => {
                for index in 0..self.callees.len() {
                    if self.callees[index].labels > 0 {
                        let missing = self.callees[index].labels + self.random.below(2);
                        self.call_function(index, Some(missing));
                    }
                }
            }
            _ => {}
        }
    }

    fn call_overflow(&mut self) {
        let arguments = vec![Constant(WORD, 0); self.overflow_arguments];
        self.call(
            Ty::Unit,
            FunctionRef::Function(Fixed::Overflow.id(), List::new(&[])),
            &arguments,
        );
    }

    /// Defines a function that calls itself, and takes stack for arguments, a local or storage.
    pub fn overflow(&mut self) {
        let (unit, word) = (self.scalar(Ty::Unit), self.scalar(WORD));
        self.overflow_arguments = self.random.pick(&[0, 0, 0, 2_000]);
        let parameters = vec![word; self.overflow_arguments];

        self.begin_item(0, 0);
        self.begin_body(&parameters, unit);
        self.push(Statement::Abort(StackOverflow));
        self.end_body(Fixed::Abort.id(), Constant(Ty::Unit, 0));

        let length = if parameters.is_empty() {
            self.random.pick(&[0, 4_000, 1 << 27, 1 << 44, 1 << 57])
        } else {
            0
        };
        let array = Ty::Term(self.add_term(Term::FixedArray(WORD, length)));
        let (local, storage) = if self.random.one_in(2) {
            (array, WORD)
        } else {
            (WORD, array)
        };

        self.begin_body(&parameters, unit);
        self.local(local);
        let pointer = self.open_storage();
        self.call_overflow();

        // O3 drops storage that nothing uses, and would then turn the call into an endless loop.
        if self.is_for_o3 {
            let hide = Intrinsic::BlackBox(Ty::NonNull);
            self.intrinsic(Ty::NonNull, hide, &[Operand::Copy(pointer)]);
        }
        self.close_storage(pointer, storage);
        self.end_body(Fixed::Overflow.id(), Constant(Ty::Unit, 0));
    }
}
