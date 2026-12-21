// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Noting what each statement does with its places.

ghost { from Rattle.elaborate.specs.Internal.Drafting use HasOp, HasRvalue, HasValue, Keeps };

use crate::draft::Draft;
use crate::op::{Callee, Op, Rvalue, Value};
use crate::place::Use;
use types::Access;

impl Draft {
    pub(super) fn mark_value(&mut self, value: Value)
        requires { HasValue self.old value }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        match value {
            Value::Copy(place) => self.places.mark(place, Use::Read),
            Value::Move(place) => self.places.mark(place, Use::Moved),
            Value::Constant(..) => {}
        }
    }

    #[inline(always)]
    pub(super) fn mark_uses(&mut self, op: Op)
        requires { HasOp self.old op }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        match op {
            Op::Assign(place, rvalue) => {
                self.places.mark(place, Use::Written);
                self.mark_rvalue(rvalue);
            }
            Op::Call(place, callee, _) => {
                self.places.mark(place, Use::Written);
                if let Callee::Pointer(value) = callee {
                    self.mark_value(value);
                }
            }
            Op::Store(place, value) => {
                self.places.mark(place, Use::Written);
                self.mark_value(value);
                if self.is_reachable {
                    self.places.mark(place, Use::Stored);
                }
            }
            Op::Unpack(place, _) => self.places.mark(place, Use::Unpacked),
            Op::Release(place) => {
                if self.is_reachable {
                    self.places.mark(place, Use::Released);
                }
            }
            Op::Switch(place) => self.places.mark(place, Use::Switched),
            Op::Branch(value) | Op::Return(value) => self.mark_value(value),
            Op::Await {
                destination,
                future,
                ..
            } => {
                self.places.mark(destination, Use::Written);
                self.places.mark(future, Use::Lent);
                self.places.mark(future, Use::Awaited);
            }
            _ => {}
        }
    }

    #[inline]
    fn mark_rvalue(&mut self, rvalue: Rvalue)
        requires { HasRvalue self.old rvalue }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        match rvalue {
            Rvalue::Value(value)
            | Rvalue::Unary(_, value)
            | Rvalue::Cast(value)
            | Rvalue::Repeat(value, _)
            | Rvalue::ToSlice(value, _) => self.mark_value(value),
            Rvalue::Binary(_, left, right) | Rvalue::Checked(_, left, right) => {
                self.mark_value(left);
                self.mark_value(right);
            }
            Rvalue::Borrow(Access::Shared, place)
            | Rvalue::Reborrow(Access::Shared, place)
            | Rvalue::Address(false, place) => self.places.mark(place, Use::Shared),
            Rvalue::Borrow(Access::Owning | Access::OwningPinned, place) => {
                self.places.mark(place, Use::Shared);
                self.places.mark(place, Use::Moved);
            }
            Rvalue::Borrow(_, place) | Rvalue::Reborrow(_, place) | Rvalue::Address(true, place) =>
                self.places.mark(place, Use::Lent),
            Rvalue::VariantOf(place) => self.places.mark(place, Use::Switched),
            _ => {}
        }
    }
}
