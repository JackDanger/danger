// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Storage and pointers in dense functions. Most of it never escapes.

use crate::dense::Pointer;
use crate::generator::Generator;
use crate::scalars::{INTEGERS, width};
use crate::types::{Type, TypeId};
use crate::values::{Root, place};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Format, FunctionRef, IntTy, Intrinsic, List, Mode, Operand, Ordering, Projection,
    Rvalue, Statement, Ty,
};

impl Generator {
    /// It returns the pointer that it is given.
    pub fn escape_function(&mut self) {
        let pointer = self.scalar(Ty::NonNull);
        self.begin_item(0, 0);
        self.begin_body(&[pointer], pointer);
        self.end_body(escape_id(), Copy(0));
    }

    pub fn dense_memory(&mut self, depth: u32) {
        if self.dense.pointers.is_empty() || self.random.one_in(6) {
            return self.dense_storage(depth);
        }
        let position = self.random.below(self.dense.pointers.len() as u32) as usize;
        let (pointer, mut path) = (self.dense.pointers[position], Vec::new());
        let (start, root, ty) = (
            Copy(pointer.local),
            self.ty(pointer.ty),
            self.part_of(pointer.ty, &mut path),
        );

        match self.random.below(12) {
            0..=2 => self.assign_any(ty, Rvalue::Load(place(start, root, &path))),
            3..=5 => {
                let value = self.value(ty);
                self.push(Statement::Store(place(start, root, &path), value));
            }
            6 => self.visit_place(
                Root {
                    pointer: start,
                    ty: root,
                    is_writable: true,
                },
                &mut path,
                ty,
            ),
            7 | 8 => self.pun(pointer),
            choice => {
                let address =
                    self.compute(Ty::NonNull, Rvalue::AddressOf(place(start, root, &path)));
                match self.view(ty) {
                    Type::Scalar(scalar) if choice == 9 && INTEGERS.contains(&scalar) => {
                        self.dense_atomic(address, scalar)
                    }
                    _ => self.point(address, ty, position),
                }
            }
        }
    }

    /// Sometimes gives a value straight from memory, from a local's field or from a call.
    pub fn borrowed_value(&mut self, ty: TypeId) -> Option<Operand> {
        let mir_ty = self.ty(ty);
        let tries = if self.prefers_large && !matches!(self.view(ty), Type::Scalar(_)) {
            4
        } else {
            self.random.below(2)
        };

        for _ in 0..tries {
            match self.random.below(3) {
                0 if !self.dense.pointers.is_empty() => {
                    let (pointer, mut path) = (self.random.pick(&self.dense.pointers), Vec::new());
                    if self.part_of(pointer.ty, &mut path) == ty {
                        let root = self.ty(pointer.ty);
                        return Some(self.compute(
                            mir_ty,
                            Rvalue::Load(place(Copy(pointer.local), root, &path)),
                        ));
                    }
                }
                1 if !self.assigned.is_empty() => {
                    let (local, whole) = self.random.pick(&self.assigned);
                    let used = self.used_variants(whole);
                    let fields = self.fields(whole, used[0]);
                    let index = self.random.below(fields.len().max(1) as u32);
                    if used.len() == 1 && fields.get(index as usize) == Some(&ty) {
                        return Some(
                            self.compute(mir_ty, Rvalue::Extract(Copy(local), used[0], index)),
                        );
                    }
                }
                2 if self.calls_left > 0
                    && !self.callees.is_empty()
                    && self.dense.call_odds <= 10 =>
                {
                    let index = self.random.below(self.callees.len() as u32) as usize;
                    if self.callees[index].result == ty && self.callees[index].type_count == 0 {
                        self.calls_left -= 1;
                        let mut arguments = Vec::new();
                        for parameter in self.callees[index].parameters.clone() {
                            arguments.push(self.value(parameter));
                        }
                        let callee = FunctionRef::Function(self.callees[index].id, List::new(&[]));
                        return Some(self.call(mir_ty, callee, &arguments));
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn dense_storage(&mut self, depth: u32) {
        let (byte, count) = (
            self.scalar(Ty::Int(IntTy::U8)),
            self.random.pick(&[8, 9, 12, 16, 19]),
        );
        let ty = if self.random.one_in(4) {
            self.intern(Type::Array(byte, count))
        } else {
            self.common_type()
        };
        let (value, mir_ty) = (self.value(ty), self.ty(ty));

        let (local, outer) = (self.open_storage(), self.dense.pointers.len());
        self.store(Copy(local), mir_ty, value);
        if self.random.one_in(10) {
            self.print_misalignment(Copy(local), mir_ty);
        }
        self.dense.pointers.push(Pointer {
            local,
            ty,
            may_move: false,
        });
        for _ in 0..self.random.below(3) * depth.min(1) {
            self.dense_memory(0);
            self.dense_body(depth - 1);
        }
        if !self.random.one_in(4) {
            let whole = self.load(Copy(local), mir_ty);
            self.show(whole, ty);
        }
        self.dense.pointers.truncate(outer);
        self.close_storage(local, mir_ty);
    }

    /// It stays out of enums, whose variants may change.
    fn part_of(&mut self, ty: TypeId, path: &mut Vec<Projection>) -> TypeId {
        let used = self.used_variants(ty);
        let fields = self.fields(ty, used[0]);
        if used.len() > 1 || fields.is_empty() || self.random.one_in(4) {
            return ty;
        }

        let index = self.random.below(fields.len() as u32);
        let constant = Constant(Ty::Usize, index as u64);
        match (self.view(ty), self.random.below(6)) {
            (Type::Array(..), 0) => {
                path.push(Projection::Element(self.varying(fields.len() as u64)))
            }
            (Type::Array(..), 1) => path.push(Projection::Element(
                self.dense_constant(Ty::Usize, index as u64),
            )),
            (Type::Array(..), 2) => {
                let back = self.random.below(index + 1) as u64;
                let back = self.dense_constant(Ty::Isize, back.wrapping_neg());
                path.extend_from_slice(&[Projection::Element(constant), Projection::Further(back)]);
            }
            _ => path.push(Projection::Field(used[0], index)),
        }
        self.part_of(fields[index as usize], path)
    }

    /// Keeps an address in a new pointer, or in one that ends no later than its target.
    fn point(&mut self, mut address: Operand, ty: TypeId, target: usize) {
        let id = self.scalar(Ty::NonNull);
        if self.random.one_in(3) {
            address = self.through_memory(address, id, id);
        } else if self.random.one_in(2 * self.dense.call_odds) {
            address = self.call(
                Ty::NonNull,
                FunctionRef::Function(escape_id(), List::new(&[])),
                &[address],
            );
        }

        for position in target..self.dense.pointers.len() {
            let other = self.dense.pointers[position];
            if other.may_move && other.ty == ty && !self.random.one_in(3) {
                return self.set(other.local, Rvalue::Operand(address));
            }
        }
        let local = self.local(Ty::NonNull);
        self.set(local, Rvalue::Operand(address));
        self.dense.pointers.push(Pointer {
            local,
            ty,
            may_move: true,
        });
    }

    /// Reads or writes a scalar anywhere in an array of bytes.
    fn pun(&mut self, pointer: Pointer) {
        let byte = self.scalar(Ty::Int(IntTy::U8));
        let Type::Array(element, count) = self.view(pointer.ty) else {
            return;
        };
        if element != byte || count < 8 {
            return;
        }

        for _ in 0..1 + self.random.below(4) {
            let integer = self.random.pick(&INTEGERS);
            let (ty, size) = self.random.pick(&[
                (integer, width(integer) / 8),
                (integer, width(integer) / 8),
                (Ty::Float(Format::Binary32), 4),
                (Ty::Float(Format::Binary64), 8),
            ]);
            let offset =
                self.random.below(count - size + 1) & self.random.pick(&[u32::MAX, !3, !7]);
            let start = self.intrinsic(
                Ty::NonNull,
                Intrinsic::Offset,
                &[Copy(pointer.local), Constant(Ty::Isize, offset as u64)],
            );

            if self.random.one_in(2) {
                let value = self.input(ty);
                self.push(Statement::Store(
                    place(start, ty, &[Projection::Unaligned]),
                    value,
                ));
            } else {
                let value =
                    self.compute(ty, Rvalue::Load(place(start, ty, &[Projection::Unaligned])));
                self.print_scalar(value, ty);
                self.assign_scalar(ty, Rvalue::Operand(value));
            }
        }
    }

    fn dense_atomic(&mut self, address: Operand, ty: Ty) {
        let order = self
            .random
            .pick(&[Ordering::AcquireRelease, Ordering::SeqCst]);
        let (first, second) = (self.input(ty), self.input(ty));
        let current = self.intrinsic(ty, Intrinsic::AtomicLoad(order, ty), &[address]);

        let old = match self.random.below(5) {
            0 => self.intrinsic(ty, Intrinsic::Swap(order, ty), &[address, first]),
            1 => self.intrinsic(
                ty,
                Intrinsic::Fetch(BinaryOp::Add(Mode::Wrapping), order, ty),
                &[address, first],
            ),
            2 | 3 => {
                let expected = self.random.pick(&[current, first]);
                self.intrinsic(
                    ty,
                    Intrinsic::CompareExchange(order, ty),
                    &[address, expected, second],
                )
            }
            _ => {
                self.intrinsic(
                    Ty::Unit,
                    Intrinsic::AtomicStore(order, ty),
                    &[address, first],
                );
                current
            }
        };
        self.assign_scalar(ty, Rvalue::Operand(old));
    }
}

fn escape_id() -> base::ItemId {
    base::ItemId::from_bits(999)
}
