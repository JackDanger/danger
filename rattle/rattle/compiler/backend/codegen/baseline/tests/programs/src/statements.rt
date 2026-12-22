// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements, control flow and calls.

use crate::generator::{Generator, WORD};
use crate::items::{DEMONSTRATE, PASS};
use crate::program::Fixed;
use crate::scalars::{INTEGERS, width};
use crate::types::TypeId;
use crate::values::VARIANT;
use mir::Operand::Constant;
use mir::{BinaryOp, FunctionRef, GenericArg, List, Mode, Operand, Rvalue, Statement, Ty};

impl Generator {
    /// Writes a few statements, which nest at most this deep.
    pub fn statements(&mut self, count: u32, depth: u32) {
        for _ in 0..count {
            let choices = if depth == 0 { 16 } else { 24 };

            match self.random.below(choices) {
                0..=3 => self.scalar_statement(),
                4 | 5 | 13 if self.is_in_scope => self.show_a_local(),
                4 | 5 => self.rare_statement(),
                6 if self.is_for_o3 && self.generic_count > 0 => self.shuffle_values(),
                6 if self.avoids_declined => self.kernel(),
                6 => self.use_vectors(),
                7..=8 => {
                    let ty = self.any_type();
                    let value = self.value(ty);
                    self.show(value, ty);
                    self.keep(value, ty);
                }
                9 => self.show_a_local(),
                10 | 11 => self.call_a_function(),
                12 if self.is_generic => self.use_tables(),
                12 | 13 => self.use_memory(),
                14 => self.maybe_leave(),
                15 => self.label(),

                16 | 17 => self.cond(depth - 1),
                18 => self.any_switch(depth - 1),
                19 => self.block(depth - 1),
                20 | 21 => self.any_loop(depth - 1),
                _ => self.storage(depth - 1),
            }
        }
    }

    fn inner_statements(&mut self, depth: u32) {
        let count = self.random.below(4);
        self.statements(count, depth);

        if self.random.one_in(3) {
            self.maybe_leave();
        }
        if self.random.one_in(3) {
            self.label();
        }
    }

    fn show_a_local(&mut self) {
        if !self.assigned.is_empty() {
            let (local, ty) = self.random.pick(&self.assigned);
            self.show(Operand::Copy(local), ty);
        }
    }

    fn cond(&mut self, depth: u32) {
        let condition = self.operand(Ty::Bool);

        self.open();
        self.inner_statements(depth);
        let on_true = self.close();

        self.open();
        self.inner_statements(depth);
        let on_false = self.close();

        self.push(Statement::Cond(
            condition,
            on_true.as_body(),
            on_false.as_body(),
        ));
    }

    fn any_switch(&mut self, depth: u32) {
        let ty = self.random.pick(&INTEGERS);
        let mut keys = Vec::new();
        for _ in 0..5 {
            keys.push(self.random.integer(width(ty)));
        }

        let bits = self.random.pick(&keys);
        let key = Constant(ty, bits);
        let value = if self.is_for_o3 {
            self.maybe_hidden(ty, bits)
        } else if self.random.one_in(3) {
            key
        } else {
            self.compute(ty, Rvalue::Operand(key))
        };

        let mut arms = Vec::new();
        for arm in 0..self.random.below(4) {
            let mut own = Vec::new();
            for _ in 0..self.random.below(3) {
                own.push(self.random.pick(&keys) as u128);
            }

            self.open();
            self.print(Constant(WORD, arm as u64));
            self.inner_statements(depth);
            arms.push((own, self.close()));
        }

        self.open();
        self.inner_statements(depth);
        let otherwise = self.close();

        self.switch(value, arms, otherwise);
    }

    fn block(&mut self, depth: u32) {
        self.open();
        self.exits += 1;
        self.inner_statements(depth);
        self.print(Constant(WORD, 0));
        self.exits -= 1;

        let body = self.close();
        self.push(Statement::Block(body.as_body()));
    }

    fn any_loop(&mut self, depth: u32) {
        let count = Constant(Ty::Usize, self.random.below(4) as u64);
        let may_label = std::mem::replace(&mut self.may_label, false);

        let index = self.open_loop(count);
        self.inner_statements(depth);
        self.print_scalar(index, Ty::Usize);
        self.close_loop();

        self.may_label = may_label;
    }

    /// Opens a loop over the indices below `count`. It still ends if its body exits early.
    pub fn open_loop(&mut self, count: Operand) -> Operand {
        let next = self.local(Ty::Usize);
        self.push(Statement::Assign(
            next,
            Rvalue::Operand(Constant(Ty::Usize, 0)),
        ));

        self.open();
        self.open();
        self.exits += 2;

        let index = self.compute(Ty::Usize, Rvalue::Operand(Operand::Copy(next)));
        let is_done = self.binary(BinaryOp::Ge, Ty::Usize, index, count);
        self.open();
        self.push(Statement::Exit(1));
        self.close_if(is_done);

        self.push(Statement::Assign(
            next,
            Rvalue::Binary(
                BinaryOp::Add(Mode::Strict),
                Ty::Usize,
                index,
                Constant(Ty::Usize, 1),
            ),
        ));
        index
    }

    pub fn close_loop(&mut self) {
        self.exits -= 2;

        let body = self.close();
        self.push(Statement::Loop(body.as_body()));
        let block = self.close();
        self.push(Statement::Block(block.as_body()));
    }

    /// Storage that has to keep its value while other statements run.
    fn storage(&mut self, depth: u32) {
        let ty = self.any_type();
        let (value, mir_ty) = (self.value(ty), self.ty(ty));
        let may_label = std::mem::replace(&mut self.may_label, false);

        let pointer = self.open_storage();
        self.store(Operand::Copy(pointer), mir_ty, value);
        self.print_misalignment(Operand::Copy(pointer), mir_ty);
        self.inner_statements(depth);

        let loaded = self.load(Operand::Copy(pointer), mir_ty);
        if self.random.one_in(2) {
            self.close_storage(pointer, mir_ty);
            self.show(loaded, ty);
        } else {
            self.show(loaded, ty);
            self.close_storage(pointer, mir_ty);
        }

        self.may_label = may_label;
    }

    fn maybe_leave(&mut self) {
        let condition = self.operand(Ty::Bool);
        self.open();

        if self.exits > 0 {
            let depth = self.random.below(self.exits);
            self.push(Statement::Exit(depth));
        } else if self.random.one_in(8) {
            self.print_checksum();
            let value = self.value(self.result);
            self.push(Statement::Return(value));
        }

        self.close_if(condition);
    }

    pub fn label(&mut self) {
        if self.may_label {
            self.push(Statement::Label(self.labels));
            self.print(Constant(WORD, self.labels as u64));

            self.labels += 1;
            self.assigned.truncate(self.assigned_at_entry);
        }
    }

    pub fn call_a_function(&mut self) {
        if self.calls_left > 0 && !self.callees.is_empty() {
            self.calls_left -= 1;
            let index = self.random.below(self.callees.len() as u32);
            self.call_function(index as usize, None);
        }
    }

    /// A coroutine is resumed at `label`, or else at any label that it has.
    pub fn call_function(&mut self, index: usize, label: Option<u32>) {
        let (id, labels) = (self.callees[index].id, self.callees[index].labels);
        let types = [self.any_type(), self.any_type()];
        let generic_args = self.generic_args(&types[..self.callees[index].type_count as usize]);

        let mut arguments = Vec::new();
        for declared in self.callees[index].parameters.clone() {
            let ty = self.substitute(declared, types[0], types[1]);
            arguments.push(self.value(ty));
        }
        let result = self.substitute(self.callees[index].result, types[0], types[1]);
        let destination = self.destination(result);

        let direct = FunctionRef::Function(id, List::new(&generic_args));
        let callee = match self.random.below(5) {
            way if (way < 2 && self.is_generic)
                || (self.is_in_scope && generic_args.is_empty()) =>
                FunctionRef::Indirect(self.compute(Ty::NonNull, Rvalue::FunctionPointer(direct))),
            2 if generic_args.is_empty() =>
                FunctionRef::IndirectC(self.compute(Ty::NonNull, Rvalue::CFunctionPointer(id))),
            _ => direct,
        };

        if labels == 0 {
            self.push(Statement::Call(destination, callee, List::new(&arguments)));
        } else {
            let label = Constant(VARIANT, label.unwrap_or(self.random.below(labels)) as u64);
            let tag = self.open_storage();
            self.store(Operand::Copy(tag), VARIANT, label);

            arguments.push(Operand::Copy(tag));
            self.push(Statement::Call(destination, callee, List::new(&arguments)));
            self.close_storage(tag, VARIANT);
        }

        self.show(Operand::Copy(destination), result);
    }

    pub fn generic_args(&mut self, types: &[TypeId]) -> Vec<GenericArg> {
        let mut arguments = Vec::new();
        for &ty in types {
            arguments.push(GenericArg::Known(self.term(ty)));
            arguments.push(GenericArg::Known(self.witness(ty)));
        }
        arguments
    }

    fn use_tables(&mut self) {
        let ty = self.any_type();
        let (mir_ty, witness) = (self.ty(ty), self.witness(ty));
        let table = self.compute(Ty::NonNull, Rvalue::TablePointer(witness));

        let witnesses = [
            GenericArg::Known(witness),
            GenericArg::FromTable(table),
            GenericArg::TablePart(table, 2),
        ];
        let types = [
            GenericArg::Known(self.term(ty)),
            GenericArg::TablePart(table, 0),
            GenericArg::TablePart(table, 1),
        ];

        let measure = match self.random.below(9) {
            0 => Rvalue::SizeOf(mir_ty),
            1 => Rvalue::AlignOf(mir_ty),
            2 => Rvalue::SizeFrom(self.random.pick(&types)),
            3 => Rvalue::AlignFrom(self.random.pick(&types)),
            4 => {
                let (left, right) = (self.random.pick(&witnesses), self.random.pick(&witnesses));
                let is_same = self.compute(Ty::Bool, Rvalue::IsSame(left, right));
                return self.print_scalar(is_same, Ty::Bool);
            }
            5 => {
                let (witness, seed) = (self.random.pick(&witnesses), self.operand(WORD));
                self.call(
                    Ty::Unit,
                    FunctionRef::Method(witness, Fixed::Sample.id(), DEMONSTRATE, List::new(&[])),
                    &[seed],
                );
                return;
            }
            _ => {
                let witness = self.random.pick(&witnesses[..2]);
                return self.call_generic_method(ty, witness);
            }
        };

        let bytes = self.compute(Ty::Usize, measure);
        self.print_scalar(bytes, Ty::Usize);
    }

    fn call_generic_method(&mut self, ty: TypeId, witness: GenericArg) {
        let other = self.any_type();
        let generic_args = self.generic_args(&[other]);
        let arguments = [self.value(ty), self.value(other)];

        let mut callee =
            FunctionRef::Method(witness, Fixed::Sample.id(), PASS, List::new(&generic_args));
        if self.random.one_in(3) {
            callee =
                FunctionRef::Indirect(self.compute(Ty::NonNull, Rvalue::FunctionPointer(callee)));
        }

        let destination = self.destination(other);
        self.push(Statement::Call(destination, callee, List::new(&arguments)));
        self.show(Operand::Copy(destination), other);
    }
}
