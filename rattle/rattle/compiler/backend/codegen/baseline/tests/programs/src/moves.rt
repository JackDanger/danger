// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves a few values of one type around, with nothing printed in between, to test leaving out copies.

use crate::generator::Generator;
use crate::program::Fixed;
use crate::types::{Type, TypeId};
use crate::values::place;
use mir::Operand::{Constant, Copy};
use mir::{FunctionRef, GenericArg, List, Local, Projection, Rvalue, Statement, Ty};

/// Three locals, storage for one value, and storage for three.
#[derive(Clone, Copy)]
struct Homes {
    ty: TypeId,
    locals: [Local; 3],
    single: Local,
    array: Local,
}

impl Generator {
    pub fn shuffle_values(&mut self) {
        let ty = self.any_type();
        let array_ty = self.intern(Type::Array(ty, 3));
        let (mir_ty, mir_array) = (self.ty(ty), self.ty(array_ty));
        let may_label = std::mem::replace(&mut self.may_label, false);

        let locals = [self.new_value(ty), self.new_value(ty), self.new_value(ty)];
        let (one, three) = (self.value(ty), self.value(array_ty));
        let (single, array) = (self.open_storage(), self.open_storage());
        self.store(Copy(single), mir_ty, one);
        self.store(Copy(array), mir_array, three);

        self.some_moves(
            Homes {
                ty,
                locals,
                single,
                array,
            },
            10,
            2,
        );

        let last = self.random.pick(&locals);
        self.show(Copy(last), ty);
        let (one, three) = (
            self.load(Copy(single), mir_ty),
            self.load(Copy(array), mir_array),
        );
        self.show(one, ty);
        self.show(three, array_ty);

        self.close_storage(array, mir_array);
        self.close_storage(single, mir_ty);
        self.may_label = may_label;
    }

    fn new_value(&mut self, ty: TypeId) -> Local {
        let (value, mir_ty) = (self.value(ty), self.ty(ty));
        let local = self.local(mir_ty);
        self.push(Statement::Assign(local, Rvalue::Operand(value)));
        local
    }

    fn some_moves(&mut self, homes: Homes, most: u32, depth: u32) {
        for _ in 0..1 + self.random.below(most) {
            match self.random.below(if depth == 0 { 8 } else { 10 }) {
                8 => {
                    let condition = self.operand(Ty::Bool);
                    self.open();
                    self.some_moves(homes, 3, depth - 1);
                    self.close_if(condition);
                }
                9 => {
                    self.open_loop(Constant(Ty::Usize, 2));
                    self.some_moves(homes, 4, depth - 1);
                    self.close_loop();
                }
                7 => self.slide_pair(homes),
                choice => self.one_move(homes, choice),
            }
        }
    }

    fn one_move(&mut self, homes: Homes, choice: u32) {
        let ty = self.ty(homes.ty);
        let (local, other) = (
            self.random.pick(&homes.locals),
            Copy(self.random.pick(&homes.locals)),
        );
        let further = [Projection::Further(Constant(
            Ty::Usize,
            self.random.below(3) as u64,
        ))];
        let at = if self.random.one_in(2) {
            place(Copy(homes.single), ty, &[])
        } else {
            place(Copy(homes.array), ty, &further)
        };

        match (choice, ty) {
            (0 | 1, _) => self.push(Statement::Assign(local, Rvalue::Load(at))),
            (2 | 3, _) => self.push(Statement::Store(at, other)),
            (4, Ty::Term(term)) => {
                let generic_args = [GenericArg::Known(term)];
                let identity =
                    FunctionRef::Function(Fixed::Identity.id(), List::new(&generic_args));
                self.push(Statement::Call(local, identity, List::new(&[other])));
                self.push(Statement::Store(at, Copy(local)));
            }
            _ => self.push(Statement::Assign(local, Rvalue::Operand(other))),
        }
    }

    /// Moves two elements up by one, as one value.
    fn slide_pair(&mut self, homes: Homes) {
        let pair_ty = self.intern(Type::Array(homes.ty, 2));
        let (ty, pair) = (self.ty(homes.ty), self.ty(pair_ty));
        let further = [Projection::Further(Constant(Ty::Usize, 1))];

        let second = self.compute(
            Ty::NonNull,
            Rvalue::AddressOf(place(Copy(homes.array), ty, &further)),
        );
        let both = self.load(Copy(homes.array), pair);
        self.store(second, pair, both);
    }
}
