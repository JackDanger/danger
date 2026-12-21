// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Expands `mem::discriminant(value)` to a call of `discriminant_with` on the value's discriminant.

ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasCallee, HasExpr, HasOperands, HasTy, HasValue, HasValues, IsReady, Keeps
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::op::{Callee, List, Name, Op, Rvalue, Value};
use crate::place::Place;
use crate::walk::Walk;
use base::{ItemId, Span};
use typeck::{Expr, ExprKind, Run, reads_variant};
use types::{Head, IntTy, LangItem, Scalar, Ty, has_gaps};

impl Walk<'_> {
    pub(crate) fn called_item(&mut self, call: Expr, id: ItemId, types: Run) -> Callee
        requires known {
            IsReady self.old × HasExpr self.old call × HasRun self.old.tree.now Column.types types
        }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasCallee self.new result }
    {
        if let Some(reference) = self.enum_argument(call)
            && let Some(callee) = self.discriminant_with(reference)
        {
            return callee;
        }
        self.item_callee(call, id, types)
    }

    pub(crate) fn use_plain_arguments(&mut self, call: Expr, values: &[Value]) -> List
        requires values { HasValues self.old values.now }
        requires known { IsReady self.old × HasExpr self.old call }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasOperands self.new result }
    {
        if values.len() == 1
            && let Some(reference) = self.enum_argument(call)
        {
            let bits = self.bits_behind(reference, values[0]);
            return self.use_all(&[bits]);
        }
        match self.known_indices(call) {
            Some(indices) => self.use_shuffled(values, indices),
            None => self.use_all(values),
        }
    }

    /// If this is such a call.
    fn enum_argument(&self, call: Expr) -> Option<Expr>
        requires known { IsReady self.now × HasExpr self.now call }
        ensures { IfSome result (HasExpr self.now) }
    {
        let ExprKind::Call(typeck::Callee::Item(id, types), run) = self.tree.kind(call) else {
            return None;
        };
        let arguments = self.tree.exprs(run);
        if arguments.len() != 1 || self.tree.types(types).len() != 2 {
            return None;
        }
        let is_enum = self.cx.types.lang(LangItem::IsEnum);
        if reads_variant(self.cx.types.find(id)?, is_enum) {
            Some(arguments[0])
        } else {
            None
        }
    }

    fn discriminant_with(&mut self, reference: Expr) -> Option<Callee>
        requires known { IsReady self.old × HasExpr self.old reference }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasCallee self.new) }
    {
        let (ty, span) = (self.tree.ty(reference), self.tree.span(reference));
        let pointee = self.cx.types.child(ty, 0);
        self.core_function(span, &["patterns"], "discriminant_with", &[pointee])
    }

    /// The discriminant of what the reference points to, as a `u64`.
    fn bits_behind(&mut self, reference: Expr, value: Value) -> Value
        requires value { HasValue self.old value }
        requires known { IsReady self.old × HasExpr self.old reference }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasValue self.new result }
    {
        let (ty, span) = (self.tree.ty(reference), self.tree.span(reference));
        let pointee = self.cx.types.child(ty, 0);
        self.used(value);
        let place = self.behind(span, ty, Rvalue::Value(value), pointee);

        let bits = self.cx.types.leaf(Head::Scalar(Scalar::Int(IntTy::U64)));
        let Some(all) = self.cx.discriminants(pointee) else {
            self.cx.report(span, Error::UncomputedDiscriminant);
            return Value::Constant(bits, 0);
        };

        // A switch comes last, since its code and its proof grow with the enum.
        let direct = match first_if_consecutive(&all) {
            Some(first) => self.by_position(span, place, bits, first),
            None => self.by_raw_tag(span, place, pointee, bits),
        };
        match direct {
            Some(read) => read,
            None => self.by_variant(span, place, bits, &all),
        }
    }

    /// Adds the position of the place's variant to `first`, as a `ty`.
    fn by_position(&mut self, span: Span, place: Place, ty: Ty, first: u64) -> Option<Value>
        requires place { Has self.old place }
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasValue self.new) }
    {
        let number = self.cx.types.leaf(Head::Scalar(Scalar::Int(IntTy::U32)));
        let position = self.computed(span, number, Rvalue::VariantOf(place));
        self.used(position);
        let offset = self.computed(span, ty, Rvalue::Cast(position));
        if first == 0 {
            return Some(offset);
        }

        let add = self.library_function(span, LangItem::WrappingAdd, &[ty])?;
        let sum = self.call_into_temporary(span, ty, add, &[offset, Value::Constant(ty, first)]);
        Some(Value::Move(sum))
    }

    /// Reads a copy of the place as a `ty`, if its enum is `Copy` and is just its tag.
    fn by_raw_tag(&mut self, span: Span, place: Place, tagged: Ty, ty: Ty) -> Option<Value>
        requires place { Has self.old place }
        requires known { IsReady self.old × HasTy self.old tagged × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasValue self.new) }
    {
        let int = self.cx.bare_tag(tagged)?;
        if !self.cx.is_copy(tagged) {
            return None;
        }

        let stored = self.cx.types.leaf(Head::Scalar(Scalar::Int(int)));
        let read = self.library_function(span, LangItem::RawTag, &[tagged, stored])?;
        let tag = self.call_into_temporary(span, stored, read, &[Value::Copy(place)]);
        let extend = self.library_function(span, LangItem::TruncatingCast, &[stored, ty])?;
        Some(Value::Move(self.call_into_temporary(span, ty, extend, &[Value::Move(tag)])))
    }

    /// Picks the number that goes with the place's variant, as a `ty`.
    fn by_variant(&mut self, span: Span, place: Place, ty: Ty, numbers: &[i128]) -> Value
        requires place { Has self.old place }
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasValue self.new result }
    {
        let picked = self.temporary(span, ty);
        self.open.draft.open(span, Name::None, Op::Switch(place));
        for variant in 0..numbers.len() {
            self.open.draft.arm(span, &[variant as u64]);
            let number = Value::Constant(ty, low_bits(numbers[variant]));
            self.assign(span, picked, Rvalue::Value(number));
        }
        self.open.draft.close(span);
        self.pending(picked)
    }
}

fn low_bits(number: i128) -> u64 {
    (number.cast_unsigned() % (1 << 64)) as u64
}

fn first_if_consecutive(discriminants: &[i128]) -> Option<u64> {
    match discriminants {
        [] => Some(0),
        [first, ..] if !has_gaps(discriminants) => Some(low_bits(*first)),
        _ => None,
    }
}
