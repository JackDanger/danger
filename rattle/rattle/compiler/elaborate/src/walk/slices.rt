// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `*vec` and `base[range]`, which become calls once it is known how they are borrowed.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, OwesPlace, Settles };
ghost { from Rattle.elaborate.specs.Internal.Typing use NamesData };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasCallee, HasExpr, HasTy, HasValue, IsReady, Keeps
};
ghost { from RattleLemmas.Options use IfSome };

use crate::op::{Callee, Rvalue, Value};
use crate::place::{Place, Use};
use crate::walk::places::need_for;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Need, Walk};
use base::Span;
use typeck::{Expr, ExprKind};
use types::{Access, LangItem, Lifetime, Ty};

impl<'a> Walk<'a> {
    /// A temporary that holds the slice or the `dyn`, so that it can be indexed or called.
    pub(crate) fn slice_holder(&mut self, todo: &mut Tasks<'a>, expr: Expr, need: Need)
        requires known { IsReady self.old × HasExpr self.old expr }
        requires todo { OwesPlace self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = self.tree.span(expr);
        let ty = self.lent_type(span, need, self.tree.ty(expr));
        let holder = self.temporary(span, ty);
        then!(self, todo, after self.lend(todo, holder, expr), [Task::Holder(holder)]);
    }

    /// A slice or a `dyn` pointer is lent as a shared one, except for a write.
    pub(crate) fn lent_type(&mut self, span: Span, need: Need, pointer: Ty) -> Ty
        requires known { IsReady self.old × HasTy self.old pointer }
        ensures keeps { Keeps self.old self.new }
        ensures typed { HasTy self.new result }
    {
        match shared_kind(self.cx.lang_of(pointer)) {
            Some(kind) if need != Need::Write => {
                let argument = self.cx.types.child(pointer, 0);
                self.cx
                    .lang_type(span, kind, &[Lifetime::Inferred], argument)
            }
            _ => pointer,
        }
    }

    /// Lends the kind of slice, text or `dyn` that the destination holds.
    pub(crate) fn lend(&mut self, todo: &mut Tasks<'a>, destination: Place, source: Expr)
        requires destination { Has self.old destination }
        requires known { IsReady self.old × HasExpr self.old source }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        match self.tree.kind(source) {
            ExprKind::Elements(owner) => self.lend_elements(todo, destination, owner),
            ExprKind::Subslice(whole, range) => {
                self.lend_subslice(todo, destination, source, whole, range)
            }
            _ if self.cx.lang_of(self.tree.ty(source)) == Some(LangItem::RefStr) => {
                then!(self, todo, [Task::Expr(Some(destination), source)]);
            }
            _ => self.reborrow(todo, destination, source),
        }
    }

    fn lend_elements(&mut self, todo: &mut Tasks<'a>, destination: Place, owner: Expr)
        requires destination { Has self.old destination }
        requires known { IsReady self.old × HasExpr self.old owner }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (ty, span) = (self.tree.ty(owner), self.tree.span(owner));
        let (access, lang) = match self.cx.lang_of(self.ty_of(destination)) {
            Some(LangItem::MutSlice) => (Access::Unique, LangItem::DerefSliceMut),
            Some(LangItem::RefSlice) => (Access::Shared, LangItem::DerefSlice),
            Some(LangItem::RefStr) => (Access::Shared, LangItem::DerefStr),
            Some(LangItem::MutDyn) => (Access::Unique, LangItem::DerefUnsizedMut),
            _ => (Access::Shared, LangItem::DerefUnsized),
        };
        let Some((_, length)) = self.cx.types.as_array(ty) else {
            return self.call_method(todo, span, destination, lang, owner, None);
        };
        then!(
            self,
            todo,
            [
                Task::Place(owner, need_for(access)),
                Task::Borrowed(span, access),
                Task::LendArray(span, destination, length),
            ]
        );
    }

    /// What a slice or a `dyn` pointer lends in this way. A pinned slice lends only to another.
    pub(crate) fn lent_contents(&mut self, span: Span, access: Access, pointer: Place) -> Place
        requires pointer { Has self.old pointer }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let ty = self.ty_of(pointer);
        if let Some(slice) = self.cx.types.argument_of(LangItem::PinRef, ty) {
            let reference = self.field(pointer, 0, 0, slice);
            return self.contents(reference);
        }

        let contents = self.contents(pointer);
        if access != Access::Shared
            && self.open.draft.places().is(contents, Use::Pinned)
            && let Some(element) = self.cx.types.argument_of(LangItem::MutSlice, ty)
        {
            // Any element does for all of them.
            let any = self.element(span, contents, 0, element);
            self.check_lendable(span, any);
            self.note_unpin(span, Access::Unique, any);
        }
        contents
    }

    pub(crate) fn lend_array(&mut self, span: Span, destination: Place, count: Ty, reference: Value)
        requires destination { Has self.old destination }
        requires reference { HasValue self.old reference }
        requires known { IsReady self.old × HasTy self.old count }
        ensures { Keeps self.old self.new }
    {
        self.used(reference);
        self.assign(span, destination, Rvalue::ToSlice(reference, count));
    }

    /// The whole is borrowed before the range is evaluated.
    fn lend_subslice(
        &mut self,
        todo: &mut Tasks<'a>,
        destination: Place,
        expr: Expr,
        whole: Expr,
        range: Expr,
    )
        requires destination { Has self.old destination }
        requires known {
            IsReady self.old
            × HasExpr self.old expr
            × HasExpr self.old whole
            × HasExpr self.old range
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (ty, span) = (self.ty_of(destination), self.tree.span(expr));
        let lent = self.temporary(span, ty);
        then!(
            self,
            todo,
            [
                Task::Lend(lent, whole),
                Task::Pending(lent),
                Task::LastOperand(range),
                Task::Subslice(span, destination, ty, self.tree.ty(range)),
            ]
        );
    }

    pub(crate) fn subslice(
        &mut self,
        span: Span,
        destination: Place,
        slice: (Ty, Value),
        range: (Ty, Value),
    )
        requires destination { Has self.old destination }
        requires slice { HasValue self.old slice.1 }
        requires range { HasValue self.old range.1 }
        requires known { IsReady self.old × HasTy self.old slice.0 × HasTy self.old range.0 }
        ensures { Keeps self.old self.new }
    {
        if let Some(callee) = self.subslice_callee(span, range.0, slice.0) {
            self.push_call(span, destination, callee, &[range.1, slice.1]);
        }
    }

    fn subslice_callee(&mut self, span: Span, range: Ty, slice: Ty) -> Option<Callee>
        requires known { IsReady self.old × HasTy self.old range × HasTy self.old slice }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasCallee self.new) }
    {
        let trait_id = self.cx.required(span, LangItem::Subslice)?;
        let (_, given) = self.cx.method(span, trait_id, range, Some(slice))?;
        let function = if self.checks_at_run_time() {
            self.library_item(span, LangItem::CheckedSubslice)?
        } else {
            trait_id.child("index")
        };

        let arguments = given.as_slice();
        self.cx.check_result(span, function, arguments, slice);
        Some(Callee::Item(function, self.type_list(arguments)))
    }
}

fn shared_kind(unique: Option<LangItem>) -> Option<LangItem>
    ensures { IfSome result NamesData }
{
    match unique? {
        LangItem::MutSlice => Some(LangItem::RefSlice),
        LangItem::MutDyn | LangItem::PinDyn => Some(LangItem::RefDyn),
        _ => None,
    }
}
