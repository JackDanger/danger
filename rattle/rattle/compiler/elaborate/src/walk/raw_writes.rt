// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes through raw pointers, after which a box or a reference may lead somewhere else.
//!
//! Such a write is taken to reach any place of the type that it writes. Safe calls are taken to make none.

ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasCallee, HasOp, HasOperands, HasTy, HasValue, IsReady
};
ghost { from RattleLemmas.Options use IfSome };

use crate::op::{Callee, List, Op, Rvalue, Value};
use crate::place::{Origin, Place, Step};
use crate::walk::Walk;
use types::{Access, Head, LangItem, Ty};

const TRANSMUTE_COPY: &str = "core::mem::bytes::transmute_copy";

impl Walk<'_> {
    /// Whether such a write from `start` on may replace a reference on the way to the place.
    pub(crate) fn may_redirect(&self, place: Place, start: usize) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now }
    {
        let mut current = place;
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            if matches!(step, Step::Deref) {
                return self.may_overwrite(parent, start);
            }
            current = parent;
        }
        false
    }

    /// Whether such a write from `start` on may replace the place, or one on the way to it.
    pub(crate) fn may_overwrite(&self, place: Place, start: usize) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now }
    {
        for position in start..self.open.draft.op_count() {
            if let Some((op, _, _)) = self.open.draft.op(position)
                && self.may_reach(op, place)
            {
                return true;
            }
        }
        false
    }

    /// A `&mut *pointer` counts as a write, and so does passing the pointer to an `unsafe fn`.
    fn may_reach(&self, op: Op, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now × HasOp self.now op }
    {
        match op {
            Op::Assign(target, Rvalue::Borrow(Access::Unique, lent)) => {
                self.may_alias(target, place) || self.may_alias(lent, place)
            }
            Op::Assign(target, _) | Op::Store(target, _) => self.may_alias(target, place),
            Op::Call(_, callee, operands) => {
                (self.passes_pointer_to(operands, place)
                    || self.packs_pointer_to(callee, place)
                    || self.copies_from(callee, operands, place))
                    && self.is_unsafe(callee)
            }
            _ => false,
        }
    }

    fn may_alias(&self, written: Place, place: Place) -> bool
        requires places { Has self.now written × Has self.now place }
        requires known { IsReady self.now }
    {
        self.is_behind_raw_pointer(written) && self.is_on_the_way(self.ty_of(written), place)
    }

    /// In the tuple of a function pointer's last arguments.
    fn packs_pointer_to(&self, callee: Callee, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now × HasCallee self.now callee }
    {
        let Callee::Pointer(Value::Copy(pointer) | Value::Move(pointer)) = callee else {
            return false;
        };
        let Some(rest) = self.cx.types.rest_of_pointer(self.ty_of(pointer)) else {
            return false;
        };
        let fields = self.cx.types.tuple_fields(rest);
        let fields = fields.as_slice();
        for index in 0..fields.len() {
            if self.leads_to(fields[index], place) {
                return true;
            }
        }
        false
    }

    /// `transmute_copy` reads through a reference as `read` does through a pointer.
    fn copies_from(&self, callee: Callee, operands: List, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now × HasOperands self.now operands }
    {
        let (Callee::Item(id, _), Some(Value::Copy(source) | Value::Move(source))) = (
            callee,
            self.open.draft.first_value(operands),
        ) else {
            return false;
        };
        matches!(self.cx.types.find(id), Some(item) if item.path().as_str() == TRANSMUTE_COPY)
            && matches!(self.cx.types.pointee(self.ty_of(source)), Some(copied)
                if self.is_on_the_way(copied, place))
    }

    fn passes_pointer_to(&self, operands: List, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now × HasOperands self.now operands }
    {
        let values = self.open.draft.values(operands);
        for index in 0..values.len() {
            if self.may_point_to(values[index], place) {
                return true;
            }
        }
        false
    }

    fn may_point_to(&self, value: Value, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now × HasValue self.now value }
    {
        let (Value::Copy(operand) | Value::Move(operand)) = value else {
            return false;
        };
        self.leads_to(self.ty_of(operand), place)
    }

    /// Whether a raw pointer, among any pointers and references in a row, is to a type on the way.
    fn leads_to(&self, pointer: Ty, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now × HasTy self.now pointer }
    {
        let mut current = pointer;
        loop {
            if let Some(pointee) = self.raw_pointee(current) {
                if self.is_on_the_way(pointee, place) {
                    return true;
                }
                current = pointee;
            } else if let Some(pointee) = self.cx.types.pointee(current) {
                current = pointee;
            } else {
                return false;
            }
        }
    }

    /// A `*const` may have been made from a `*mut`.
    fn raw_pointee(&self, pointer: Ty) -> Option<Ty>
        requires { HasTy self.now pointer }
        ensures { IfSome result (HasTy self.now) }
    {
        match self.cx.types.head(pointer) {
            Head::Pointer { .. } => Some(self.cx.types.child(pointer, 0)),
            _ => self.cx.types.argument_of(LangItem::NonNull, pointer),
        }
    }

    fn is_unsafe(&self, callee: Callee) -> bool
        requires known { IsReady self.now × HasCallee self.now callee }
    {
        let head = match callee {
            Callee::Item(id, _)
            | Callee::Dyn(id, _)
            | Callee::Default(id, _)
            | Callee::Written(id, _) => self.cx.function_head(id),
            Callee::Pointer(Value::Copy(pointer) | Value::Move(pointer)) => {
                Some(self.cx.types.head(self.ty_of(pointer)))
            }
            Callee::Pointer(Value::Constant(..)) => None,
        };
        matches!(head, Some(Head::Function { is_unsafe: true, .. }))
    }

    /// Whether the place has this type, or one on the way to it does.
    fn is_on_the_way(&self, ty: Ty, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now × HasTy self.now ty }
    {
        let mut current = place;
        while !self.cx.types.may_unify(self.ty_of(current), ty) {
            let Origin::Inside(parent, _) = self.open.draft.places().origin(current) else {
                return false;
            };
            current = parent;
        }
        true
    }
}
