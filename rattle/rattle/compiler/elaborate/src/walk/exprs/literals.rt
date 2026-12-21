// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values that are built from their parts: structs, variants, tuples and arrays.

ghost { from Rattle.elaborate.specs.Internal.Bound use bound };
ghost { from Rattle.elaborate.specs.Internal.Ends use value_end, value_terms };
ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    CanDeliver, Has, HasExpr, HasFieldTys, HasGiven, HasRvalue, HasTy, HasValue, HasValues, IsReady,
    Keeps
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::op::{Rvalue, Value, in_declared_order};
use crate::place::Place;
use crate::walk::places::Need;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Delivery, Walk};
use base::checked::to_u32;
use base::{ItemId, SmallVec, Span};
use limits::TUPLE_WIDTH;
use typeck::{Expr, Run};
use types::{Access, Head, IntTy, LangItem, Lifetime, Scalar, Ty};

impl<'a> Walk<'a> {
    pub(crate) fn construct(&mut self, variant: u32, fields: &[Value]) -> Rvalue
        requires fields { HasValues self.old fields.now }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasRvalue self.new result }
    {
        Rvalue::Construct(variant, self.use_all(fields))
    }

    /// A slice of the static's bytes, in the type that holds it.
    pub(super) fn text(&mut self, to: Delivery, id: ItemId, count: u64)
        requires known { IsReady self.old × CanDeliver self.old to }
        ensures { Keeps self.old self.new }
    {
        let span = self.tree.span(to.expr);
        let Some(of_slice) = self.cx.types.lang(LangItem::RefSlice) else {
            return self
                .cx
                .report(span, Error::MissingLangItem(LangItem::RefSlice));
        };
        let byte = self.cx.types.leaf(Head::Scalar(Scalar::Int(IntTy::U8)));
        let length = self.cx.types.leaf(Head::Number(count));
        let array = self.cx.types.make(Head::Array, &[], &[byte, length]);
        let reference = self.cx.types.reference(Access::Shared, array);
        let pointer = self.computed(span, reference, Rvalue::Static(id));

        let lifetime = [Lifetime::Inferred];
        let slice_ty = self
            .cx
            .types
            .make(Head::Named(of_slice), &lifetime, &[byte]);
        self.used(pointer);
        let slice = self.computed(span, slice_ty, Rvalue::ToSlice(pointer, length));
        let whole = self.construct(0, &[slice]);
        self.deliver(to, whole);
    }

    /// The same as `construct`, but it first makes the inner tuples that hold a long tuple's later fields.
    pub(crate) fn construct_nested(
        &mut self,
        span: Span,
        ty: Ty,
        variant: u32,
        fields: &[Value],
    ) -> Rvalue
        requires fields { HasValues self.old fields.now }
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasRvalue self.new result }
    {
        if fields.len() <= TUPLE_WIDTH || self.cx.types.rest_of_tuple(ty).is_none() {
            return self.construct(variant, fields);
        }

        let (rows, mut left) = (self.cx.types.tuple_rows(ty), SmallVec::from_slice(fields));
        for level in (1..rows.len()).rev() {
            let start = level.saturating_mul(TUPLE_WIDTH).min(left.len());
            let rvalue = self.construct(0, &left.as_slice()[start..]);
            let inner = self.computed(span, rows.as_slice()[level], rvalue);
            left.truncate(start);
            left.push(inner);
        }
        self.construct(0, left.as_slice())
    }

    /// Evaluates the fields as they are written, and lists them as they are declared.
    pub(super) fn literal(&mut self, todo: &mut Tasks<'a>, to: Delivery, variant: u32, fields: Run)
        requires known {
            IsReady self.old
            × CanDeliver self.old to
            × HasRun self.old.tree.now Column.fields fields
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let written = self.tree.fields(fields);
        let mut exprs = SmallVec::new();
        for &(_, expr) in written {
            exprs.push(expr);
        }
        then!(self, todo, after self.operands(todo, exprs.as_slice()), [
            Task::Literal(to, variant, written)
        ]);
    }

    pub(crate) fn finish_literal(
        &mut self,
        to: Delivery,
        variant: u32,
        written: &[(u32, Expr)],
        values: &[Value],
    )
        requires values { HasValues self.old values.now }
        requires count { length values.now ≡ length written.now }
        requires known { IsReady self.old × CanDeliver self.old to }
        ensures { Keeps self.old self.new }
    {
        let mut is_in_order = true;
        for position in 0..written.len() {
            is_in_order &= written[position].0 as usize == position;
        }
        let rvalue = if is_in_order {
            let (span, ty) = (self.tree.span(to.expr), self.tree.ty(to.expr));
            self.construct_nested(span, ty, variant, values)
        } else {
            self.construct(
                variant,
                in_declared_order(numbered(written, values)).as_slice(),
            )
        };
        self.deliver(to, rvalue);
    }

    /// The base is evaluated last, and keeps the fields that aren't taken from it.
    pub(super) fn updated(&mut self, todo: &mut Tasks<'a>, to: Delivery, fields: Run, base: Expr)
        requires known {
            IsReady self.old
            × CanDeliver self.old to
            × HasRun self.old.tree.now Column.fields fields
            × HasExpr self.old base
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let written = self.tree.fields(fields);
        then!(self, todo, after self.field_operands(todo, written), [
            Task::UpdateBase(to, written, base)
        ]);
    }

    pub(crate) fn update_base(
        &mut self,
        todo: &mut Tasks<'a>,
        to: Delivery,
        given: Vec<(u32, Value)>,
        base: Expr,
    )
        requires given { HasGiven self.old given }
        requires known { IsReady self.old × CanDeliver self.old to × HasExpr self.old base }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (types, span) = (self.cx.fields(self.tree.ty(base), 0), self.tree.span(base));
        let (mut need, mut all) = (Need::Read, Vec::new());
        for &ty in types.as_slice() {
            let index = to_u32(all.len());
            if given_value(&given, index).is_none() && !self.cx.is_copy(ty) {
                need = Need::Move;
            }
            all.push((index, ty));
        }
        then!(self, todo, after self.place_for_fields(todo, base, need), [
            Task::Update(to, span, given, all)
        ]);
    }

    pub(crate) fn finish_update(
        &mut self,
        to: Delivery,
        span: Span,
        given: &[(u32, Value)],
        all: &[(u32, Ty)],
        whole: Place,
    )
        requires given { HasGiven self.old given.now }
        requires whole { Has self.old whole }
        requires known { IsReady self.old × CanDeliver self.old to × HasFieldTys self.old all.now }
        ensures { Keeps self.old self.new }
    {
        let mut values = Vec::new();
        for &(index, ty) in all {
            values.push(match given_value(given, index) {
                Some(value) => value,
                None => {
                    let field = self.field(whole, 0, index, ty);
                    self.consume(span, field)
                }
            });
        }
        let rvalue = self.construct(0, &values);
        self.deliver(to, rvalue);
    }

    pub(crate) fn repeated(&mut self, element: Expr, count: Ty, evaluated: Value) -> Rvalue
        requires evaluated { HasValue self.old evaluated }
        requires known { IsReady self.old × HasTy self.old count × HasExpr self.old element }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasRvalue self.new result }
    {
        let span = self.tree.span(element);
        let value = match evaluated {
            Value::Move(temporary) => self.consume(span, temporary),
            other => other,
        };
        if self.tree.is_constant(element) {
            // Each use of a constant is a copy of its bytes, whatever its type.
            self.used(value);
        } else if let Value::Move(_) = value
            && let Some(copy) = self.cx.required(span, LangItem::Copy)
        {
            self.cx
                .report(span, Error::Unimplemented(copy, self.tree.ty(element)));
        }
        Rvalue::Repeat(value, count)
    }
}

/// Each value with the index of the field that it was written for.
pub(crate) fn numbered(written: &[(u32, Expr)], values: &[Value]) -> Vec<(u32, Value)>
    requires { length values.now ≡ length written.now }
    ensures has { bound result (λ it. value_end it.1) ≤ bound values.now value_end }
    ensures typed { bound result (λ it. value_terms it.1) ≤ bound values.now value_terms }
{
    let mut all = Vec::new();
    for position in 0..written.len() {
        all.push((written[position].0, values[position]));
    }
    all
}

fn given_value(given: &[(u32, Value)], wanted: u32) -> Option<Value>
    ensures has { IfSome result (λ it. value_end it ≤ bound given.now (λ x. value_end x.1)) }
    ensures typed { IfSome result (λ it. value_terms it ≤ bound given.now (λ x. value_terms x.1)) }
{
    for &(index, value) in given {
        if index == wanted {
            return Some(value);
        }
    }
    None
}
