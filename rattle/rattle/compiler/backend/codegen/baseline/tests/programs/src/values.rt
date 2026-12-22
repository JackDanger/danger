// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes and prints values of any type.
//!
//! Each step either takes the type apart in place or leaves it to the type's generic impl. So a
//! value that was laid out at compile time is often read by a layout from run time, and the reverse.

use crate::generator::{Generator, WORD};
use crate::items::{MAKE, SHOW, SHOW_AT};
use crate::program::Fixed;
use crate::types::{Type, TypeId};
use mir::Operand::Constant;
use mir::{
    Arm, BodyBuf, FunctionRef, GenericArg, IntTy, List, Operand, Place, Projection, Rvalue,
    Statement, Ty,
};

pub const VARIANT: Ty = Ty::Int(IntTy::U32);

/// Where a place starts.
#[derive(Clone, Copy)]
pub struct Root {
    pub pointer: Operand,
    pub ty: Ty,
    pub is_writable: bool,
}

impl Generator {
    pub fn value(&mut self, ty: TypeId) -> Operand {
        if self.dense.hash.is_some()
            && let Some(value) = self.borrowed_value(ty)
        {
            return value;
        }
        if let Type::Scalar(scalar) = self.view(ty) {
            return self.operand(scalar);
        }
        if let Some(local) = self.find_local(ty) {
            if self.random.one_in(2) {
                return Operand::Copy(local);
            }
        }

        let is_in_place = !self.is_generic || !self.random.one_in(4);
        match self.view(ty) {
            Type::Named(..) | Type::Array(..) if is_in_place => {
                let used = self.used_variants(ty);
                let variant = self.random.pick(&used);
                self.construct(ty, variant)
            }
            Type::Uninit(inner) if is_in_place => {
                let value = self.value(inner);
                self.through_memory(value, inner, ty)
            }
            _ => {
                let seed = self.operand(WORD);
                self.make(ty, seed)
            }
        }
    }

    pub fn make(&mut self, ty: TypeId, seed: Operand) -> Operand {
        let (result, witness) = (self.ty(ty), self.witness(ty));
        self.call(result, method(GenericArg::Known(witness), MAKE), &[seed])
    }

    pub fn construct(&mut self, ty: TypeId, variant: u32) -> Operand {
        let mut operands = Vec::new();
        for field in self.fields(ty, variant) {
            operands.push(self.value(field));
        }

        let mir_ty = self.ty(ty);
        self.compute(
            mir_ty,
            Rvalue::Construct(mir_ty, variant, List::new(&operands)),
        )
    }

    pub fn through_memory(&mut self, value: Operand, from: TypeId, to: TypeId) -> Operand {
        let (from, to) = (self.ty(from), self.ty(to));

        let pointer = self.open_storage();
        self.store(Operand::Copy(pointer), from, value);
        let loaded = self.load(Operand::Copy(pointer), to);
        self.close_storage(pointer, from);
        loaded
    }

    pub fn show(&mut self, value: Operand, ty: TypeId) {
        let is_opaque = matches!(
            self.view(ty),
            Type::Parameter(_) | Type::Inner(_) | Type::OpenArray
        );

        match self.random.below(8) {
            _ if !self.is_generic => self.show_in_place(value, ty),
            0 => self.show_through_dyn(value, ty),
            2.. if !is_opaque => self.show_in_place(value, ty),
            _ => {
                let witness = self.witness(ty);
                self.call(Ty::Unit, method(GenericArg::Known(witness), SHOW), &[value]);
            }
        }
    }

    fn show_through_dyn(&mut self, value: Operand, ty: TypeId) {
        let (mir_ty, witness) = (self.ty(ty), self.witness(ty));
        let table = self.compute(Ty::NonNull, Rvalue::TablePointer(witness));

        let pointer = self.open_storage();
        self.store(Operand::Copy(pointer), mir_ty, value);
        self.call(
            Ty::Unit,
            method(GenericArg::FromTable(table), SHOW_AT),
            &[Operand::Copy(pointer)],
        );
        self.close_storage(pointer, mir_ty);
    }

    pub fn show_in_place(&mut self, value: Operand, ty: TypeId) {
        match self.view(ty) {
            Type::Scalar(scalar) => self.print_scalar(value, scalar),
            Type::Uninit(inner) => {
                let contents = self.through_memory(value, ty, inner);
                self.show(contents, inner);
            }
            _ => {
                if self.random.one_in(2) {
                    self.show_fields(value, ty);
                } else {
                    self.show_stored(value, ty);
                }
            }
        }
    }

    fn show_fields(&mut self, value: Operand, ty: TypeId) {
        let variant = self.compute(VARIANT, Rvalue::VariantOf(value));
        self.print_scalar(variant, VARIANT);

        let mut arms = Vec::new();
        for own in self.used_variants(ty) {
            self.open();
            let fields = self.fields(ty, own);
            for index in 0..fields.len() {
                let field_ty = self.ty(fields[index]);
                let field = self.compute(field_ty, Rvalue::Extract(value, own, index as u32));
                self.show(field, fields[index]);
            }
            arms.push((vec![own as u128], self.close()));
        }

        self.exhaustive_switch(variant, arms);
    }

    /// Shows a value through places, overwrites some of its parts, and shows it again.
    fn show_stored(&mut self, value: Operand, ty: TypeId) {
        let root = self.ty(ty);
        let local = self.open_storage();
        let pointer = Operand::Copy(local);

        self.store(pointer, root, value);
        self.visit_place(
            Root {
                pointer,
                ty: root,
                is_writable: true,
            },
            &mut Vec::new(),
            ty,
        );
        if self.random.one_in(2) {
            let changed = self.load(pointer, root);
            self.show_fields(changed, ty);
        }

        self.close_storage(local, root);
    }

    pub fn visit_place(&mut self, root: Root, path: &mut Vec<Projection>, ty: TypeId) {
        let mir_ty = self.ty(ty);
        let has_fields = matches!(self.view(ty), Type::Named(..) | Type::Array(..));

        if !path.is_empty() && self.random.one_in(6) {
            let address = self.compute(
                Ty::NonNull,
                Rvalue::AddressOf(place(root.pointer, root.ty, path)),
            );
            return self.visit_place(
                Root {
                    pointer: address,
                    ty: mir_ty,
                    is_writable: root.is_writable,
                },
                &mut Vec::new(),
                ty,
            );
        }

        if !has_fields || !path.is_empty() && self.random.one_in(4) {
            let value = self.compute(mir_ty, Rvalue::Load(place(root.pointer, root.ty, path)));
            self.show(value, ty);

            if root.is_writable && self.random.one_in(3) {
                let value = self.value(ty);
                self.push(Statement::Store(place(root.pointer, root.ty, path), value));
            }
            return;
        }

        // Without a read of the tag, a field is the first to need the layout.
        let used = self.used_variants(ty);
        let variant = if used.len() == 1 && self.random.one_in(2) {
            Constant(VARIANT, used[0] as u64)
        } else {
            self.compute(
                VARIANT,
                Rvalue::VariantAt(place(root.pointer, root.ty, path)),
            )
        };
        self.print_scalar(variant, VARIANT);

        let mut arms = Vec::new();
        for own in self.used_variants(ty) {
            self.open();
            let fields = self.fields(ty, own);
            for index in 0..fields.len() {
                path.push(self.projection(ty, own, index as u32));
                self.visit_place(root, path, fields[index]);
                path.pop();
            }
            arms.push((vec![own as u128], self.close()));
        }

        self.exhaustive_switch(variant, arms);
    }

    fn projection(&mut self, ty: TypeId, variant: u32, index: u32) -> Projection {
        let constant = Constant(Ty::Usize, index as u64);

        match (self.view(ty), self.random.below(3)) {
            (Type::Array(..), 0) => Projection::Element(constant),
            (Type::Array(..), 1) =>
                Projection::Element(self.compute(Ty::Usize, Rvalue::Operand(constant))),
            _ => Projection::Field(variant, index),
        }
    }

    pub fn exhaustive_switch(&mut self, value: Operand, arms: Vec<(Vec<u128>, BodyBuf)>) {
        self.open();
        self.push(Statement::Unreachable);
        let otherwise = self.close();

        self.switch(value, arms, otherwise);
    }

    pub fn switch(&mut self, value: Operand, arms: Vec<(Vec<u128>, BodyBuf)>, otherwise: BodyBuf) {
        let mut views = Vec::new();
        for arm in &arms {
            views.push(Arm {
                keys: List::new(&arm.0),
                body: arm.1.as_body(),
            });
        }

        self.push(Statement::Switch(
            value,
            List::new(&views),
            otherwise.as_body(),
        ));
    }
}

pub fn place<'a>(pointer: Operand, ty: Ty, path: &'a [Projection]) -> Place<'a> {
    Place {
        pointer,
        ty,
        projections: List::new(path),
    }
}

fn method(witness: GenericArg, index: u32) -> FunctionRef<'static> {
    FunctionRef::Method(witness, Fixed::Sample.id(), index, List::new(&[]))
}
