// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparing a place with a pattern's constant.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    CanExit, Has, HasCallee, HasExpr, HasTy, HasTys, HasValue, IsReady, Keeps
};
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::draft::Depth;
use crate::op::{Callee, Name, Rvalue, Value};
use crate::place::Place;
use crate::walk::Walk;
use crate::walk::places::Need;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use base::Span;
use body::BinaryOp;
use typeck::Expr;
use types::{Access, Head, LangItem, Origin, Ty};
use walk::Preorder;

impl<'a> Walk<'a> {
    pub(crate) fn compare(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        place: Place,
        op: BinaryOp,
        constant: Value,
        target: Option<Depth>,
    )
        requires place { Has self.old place }
        requires target { CanExit self.old target }
        requires known { IsReady self.old × HasValue self.old constant }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let holds = self.temporary(span, self.cx.types.boolean());
        self.assign(
            span,
            holds,
            Rvalue::Binary(op, Value::Copy(place), constant),
        );
        self.go_on_if(todo, span, Name::None, Value::Move(holds), target);
    }

    /// An `==` that compares field by field, as a pattern does. This doesn't look inside a derived impl.
    fn structural_equality(&mut self, span: Span, ty: Ty) -> Option<Callee>
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasCallee self.new) }
    {
        let boolean = self.cx.types.boolean();
        if self.cx.witness(LangItem::PartialEq, ty).is_some() {
            let (_, lawful) = self.find_method(span, LangItem::PartialEq, ty, None, boolean)?;
            return self.unless_written(span, lawful);
        }
        let (_, loose) = self.find_method(span, LangItem::LoosePartialEq, ty, Some(ty), boolean)?;
        self.unless_written(span, loose)
    }

    fn unless_written(&mut self, span: Span, equals: Callee) -> Option<Callee>
        requires known { IsReady self.old × HasCallee self.old equals }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasCallee self.new) }
    {
        if let Callee::Item(_, arguments) = equals
            && self.has_written_impl(self.open.draft.types(arguments))
        {
            self.cx.report(span, Error::UnmatchableConstant);
            return None;
        }
        Some(equals)
    }

    /// Of `core`'s, only the one for function pointers counts, since a function may have several addresses.
    fn has_written_impl(&self, arguments: &[Ty]) -> bool
        requires known { IsReady self.now × HasTys self.now arguments.now }
    {
        let mut walk = Preorder::over(arguments);
        while let Some(part) = walk.next() {
            if self.is_written_equality(part) {
                return true;
            }
            walk.enter(self.cx.types.children(part));
        }
        false
    }

    fn is_written_equality(&self, witness: Ty) -> bool
        requires known { IsReady self.now × HasTy self.now witness }
    {
        let Head::Impl(id) = self.cx.types.head(witness) else {
            return false;
        };
        let (item, it) = (self.cx.types.item(id), self.cx.types.impl_of(id));
        if item.lang() == Some(LangItem::PartialEqForFnPtr) {
            return true;
        }
        if let Some(bound) = it.implements()
            && let Head::Bound { trait_id, .. } = item.table().head_at(bound)
        {
            return (Some(trait_id) == self.cx.types.lang(LangItem::PartialEq)
                || Some(trait_id) == self.cx.types.lang(LangItem::LoosePartialEq))
                && it.origin() != Origin::Derived
                && Some(item.krate()) != self.cx.crate_of(LangItem::PartialEq);
        }
        false
    }

    pub(super) fn compare_by_impl(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        place: Place,
        constant: Expr,
        target: Option<Depth>,
    )
        requires place { Has self.old place }
        requires target { CanExit self.old target }
        requires known { IsReady self.old × HasExpr self.old constant }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (ty, holds) = (
            self.tree.ty(constant),
            self.temporary(span, self.cx.types.boolean()),
        );
        let Some(equals) = self.structural_equality(span, ty) else {
            return;
        };

        self.open.draft.open_scope(span);
        then!(self, todo, after self.place(todo, constant, Need::Read), [
            Task::CallEquals(span, holds, equals, place),
            Task::CloseScope(span),
            Task::Give(Value::Move(holds)),
            Task::GoOnIf(span, Name::None, target),
        ]);
    }

    pub(crate) fn call_equals(
        &mut self,
        span: Span,
        holds: Place,
        equals: Callee,
        place: Place,
        wanted: Place,
    )
        requires places { Has self.old holds × Has self.old place × Has self.old wanted }
        requires equals { HasCallee self.old equals }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let operands = [
            self.borrowed(span, Access::Shared, place),
            self.borrowed(span, Access::Shared, wanted),
        ];
        self.push_call(span, holds, equals, &operands);
        self.forget_constant(span, wanted);
    }

    /// A pattern makes no value, so it runs no destructor.
    fn forget_constant(&mut self, span: Span, constant: Place)
        requires constant { Has self.old constant }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(constant);
        if self.open.draft.places().root(constant) == constant
            && !self.cx.is_trivial(ty)
            && let Some(witness) = self.cx.witness(LangItem::Drop, ty)
            && let Some(forget) = self.core_function(span, &["mem"], "forget", &[ty, witness])
        {
            self.call_into_temporary(span, self.cx.types.unit(), forget, &[Value::Move(constant)]);
        }
    }
}
