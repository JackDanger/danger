// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Coercing a pointer to a `dyn` to one that lists fewer of its bounds.

ghost { from Rattle.typeck.specs.Ids use Grows, HasExpr, HasTy, HasTys };
ghost { from RattleLemmas.Options use IfSome };

use crate::checker::Checker;
use crate::{Expr, ExprKind};
use base::SmallVec;
use types::{Access, Head, LangItem, Lifetime, Ty};

impl Checker<'_> {
    /// The result is a cast between two pointers of one kind.
    pub(crate) fn upcast(&mut self, expr: Expr, to: Ty) -> Option<Expr>
        requires { HasExpr self.old.cx expr × HasTy self.old.cx to }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let (from, span) = (self.cx.ty(expr), self.cx.span(expr));
        let (object, wanted) = (self.dyn_behind(from)?, self.dyn_behind(to)?);
        let narrowed = self.narrowed(object, wanted)?;

        let pointer = match (self.lang_of(from)?, self.lang_of(to)?) {
            (LangItem::BoxDyn, LangItem::BoxDyn) | (LangItem::PinBoxDyn, LangItem::PinBoxDyn) =>
                expr,
            (LangItem::PinDyn, LangItem::PinDyn) => self.repin(expr, from),
            (LangItem::BoxDyn | LangItem::PinBoxDyn, _)
            | (_, LangItem::BoxDyn | LangItem::PinBoxDyn | LangItem::PinDyn) => return None,
            (_, LangItem::RefDyn) => self.lend(span, expr, Access::Shared)?,
            _ => self.lend(span, expr, Access::Unique)?,
        };
        self.expect(span, narrowed, wanted);
        Some(self.cx.add(ExprKind::Cast(pointer), to, span))
    }

    fn dyn_behind(&self, pointer: Ty) -> Option<Ty>
        requires { HasTy self.now.cx pointer }
        ensures { IfSome result (HasTy self.now.cx) }
    {
        if self.lang_of(pointer) == Some(LangItem::PinBoxDyn) {
            self.dyn_argument(pointer)
        } else {
            self.dyn_of(pointer)
        }
    }

    /// The same for an `Rc` or an `Arc`.
    pub(crate) fn upcast_counted(&mut self, expr: Expr, to: Ty) -> Option<Expr>
        requires { HasExpr self.old.cx expr × HasTy self.old.cx to }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let (from, span) = (self.cx.ty(expr), self.cx.span(expr));
        if !self.is_counted_dyn(from) {
            return None;
        }
        let (object, wanted) = (self.dyn_argument(from)?, self.dyn_argument(to)?);
        let narrowed = self.narrowed(object, wanted)?;
        self.expect(span, narrowed, wanted);
        Some(self.cx.add(ExprKind::Cast(expr), to, span))
    }

    pub(super) fn is_counted_dyn(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        let Head::Named(id) = self.cx.head(ty) else {
            return false;
        };
        matches!(self.cx.items().find(id), Some(item) if item.passes_as_box().is_some())
    }

    /// A `dyn` with only those of its bounds that fit another's, if that leaves any out.
    pub(crate) fn narrowed(&mut self, object: Ty, other: Ty) -> Option<Ty>
        requires { HasTy self.old.cx object × HasTy self.old.cx other }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasTy self.new.cx) }
    {
        let listed = SmallVec::from_slice(self.cx.children(object));
        let wanted = SmallVec::from_slice(self.cx.children(other));
        if listed.len() <= wanted.len() {
            return None;
        }

        let mut kept = SmallVec::new();
        for &bound in wanted.as_slice() {
            kept.push(self.only_fit(listed.as_slice(), bound)?);
        }

        // A `for<..>` ranges over what its bound's arguments allow, and a supertrait may drop some of those.
        let binders = self.count_binders(kept.as_slice());
        if binders > 0 && binders < self.count_binders(listed.as_slice()) {
            return None;
        }
        Some(
            self.cx
                .make(Head::Dyn, &[Lifetime::Inferred], kept.as_slice()),
        )
    }

    fn only_fit(&mut self, listed: &[Ty], bound: Ty) -> Option<Ty>
        requires { HasTys self.old.cx listed.now × HasTy self.old.cx bound }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasTy self.new.cx) }
    {
        let mut found = None;
        for &own in listed {
            if self.cx.head(own) == self.cx.head(bound) && self.cx.may_unify(own, bound) {
                if found.is_some() {
                    return None;
                }
                found = Some(own);
            }
        }
        found
    }

    fn count_binders(&self, bounds: &[Ty]) -> usize
        requires { HasTys self.now.cx bounds.now }
    {
        let mut count = 0usize;
        for &bound in bounds {
            if matches!(self.cx.head(bound), Head::Bound { binds, .. } if binds > 0) {
                count = count.saturating_add(1);
            }
        }
        count
    }
}
