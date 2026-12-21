// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one type of a form that has several ways out.

ghost { from Rattle.typeck.specs.Forms use HasBranches };
ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyTy, HasExpr, HasTy };

use super::{Branches, Join};
use crate::Expr;
use crate::checker::Checker;
use crate::checker::methods::dyn_form;
use types::{Access, Head, LangItem, Ty, UnknownKind};

impl<'src> Checker<'src> {
    pub(super) fn new_join(&mut self, expected: Option<Ty>) -> Join
        requires { HasAnyTy self.old.cx expected }
        ensures { Grows self.old.cx self.new.cx × HasTy self.new.cx result.ty }
    {
        let ty = match expected {
            Some(wanted) => wanted,
            None => self.fresh(),
        };
        Join {
            ty,
            is_reached: false,
            is_weakened: false,
        }
    }

    /// A branch is told only what the context already knows, and never an earlier branch's type,
    /// which could decide a call's parameters.
    pub(crate) fn for_branch(&mut self, expected: Option<Ty>) -> Option<Ty>
        requires { HasAnyTy self.old.cx expected }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let wanted = expected?;
        if self.cx.unknown_kind(wanted) == Some(UnknownKind::Any) {
            self.solve();
        }
        if self.cx.unknown_kind(wanted) == Some(UnknownKind::Any) {
            None
        } else {
            expected
        }
    }

    /// A jump waits for `coerce_jump`, since the form's type may yet be `!`.
    pub(super) fn arrive(&mut self, join: &mut Join, value: Expr) -> Expr
        requires { HasTy self.old.cx join.old.ty × HasExpr self.old.cx value }
        ensures { Builds self.old.cx self.new.cx result × HasTy self.new.cx join.new.ty }
    {
        if self.is_jump(value) {
            return value;
        }
        join.is_reached = true;
        self.coerce(value, join.ty)
    }

    /// It also coerces a way out again, if the form's type has been weakened since.
    pub(super) fn coerce_jump(&mut self, join: Join, value: Expr) -> Expr
        requires { HasTy self.old.cx join.ty × HasExpr self.old.cx value }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if join.is_weakened || self.is_jump(value) {
            self.coerce(value, self.joined(join))
        } else {
            value
        }
    }

    /// If nothing is expected, a branch that gives a `&` turns the `&mut` of those before it into one too.
    /// So does any other pointer that theirs coerces to, such as a slice after a `&Vec<T>`.
    pub(super) fn weaken(&mut self, branches: Branches, value: Expr) -> Join
        requires { HasBranches self.old.cx branches × HasExpr self.old.cx value }
        ensures { Grows self.old.cx self.new.cx × HasTy self.new.cx result.ty }
    {
        let Branches { join, known, .. } = branches;
        if known == Some(join.ty) {
            return join;
        }

        match self.weaker_type(join.ty, value) {
            Some(ty) => Join {
                ty,
                is_weakened: true,
                ..join
            },
            None => join,
        }
    }

    /// The type that earlier branches or elements have to be coerced to, if this one can't take theirs.
    pub(crate) fn weaker_type(&mut self, earlier: Ty, value: Expr) -> Option<Ty>
        requires { HasTy self.old.cx earlier × HasExpr self.old.cx value }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let ty = self.cx.ty(value);
        if let Some(pointer) = self.common_pointer(earlier, ty) {
            return Some(pointer);
        }
        let is_weaker = self.may_lend(earlier, value)
            || self.access_of(earlier) == Some(Access::Unique)
                && self.access_of(ty) == Some(Access::Shared)
            || self.may_widen_to(earlier, ty)
            || coerces_to_raw(self.cx.head(earlier), self.cx.head(ty));
        if is_weaker || self.may_be_target(earlier, value) {
            Some(ty)
        } else {
            None
        }
    }

    /// Whether a later element can weaken an array's element type, apart from a closure's.
    pub(crate) fn has_weaker_type(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        match self.cx.head(ty) {
            Head::Reference(_) | Head::Pointer { is_mutable: true } => true,
            Head::Named(id) => dyn_form(self.cx.items(), id).is_some(),
            _ => false,
        }
    }

    /// Whether both are references, and only the earlier one may dereference to the other.
    fn may_be_target(&mut self, earlier: Ty, value: Expr) -> bool
        requires { HasTy self.old.cx earlier × HasExpr self.old.cx value }
        ensures { Grows self.old.cx self.new.cx }
    {
        if let Some((needs, owner)) = self.cx.as_reference(earlier)
            && let Some((has, pointee)) = self.cx.as_reference(self.cx.ty(value))
            && has == needs
            && !self.cx.may_unify(pointee, owner)
            && (self.cx.as_reference(owner).is_some()
                || self.candidate(LangItem::Deref, owner).is_some())
        {
            return !self.derefs_to(pointee, owner);
        }
        false
    }

    fn access_of(&self, ty: Ty) -> Option<Access>
        requires { HasTy self.now.cx ty }
    {
        match (self.cx.head(ty), self.lang_of(ty)) {
            (Head::Reference(access), _) => Some(access),
            (_, Some(LangItem::RefSlice | LangItem::RefDyn)) => Some(Access::Shared),
            (_, Some(LangItem::MutSlice | LangItem::MutDyn)) => Some(Access::Unique),
            (_, Some(LangItem::PinDyn)) => Some(Access::Pinned),
            _ => None,
        }
    }

    pub(super) fn is_jump(&self, value: Expr) -> bool
        requires { HasExpr self.now.cx value }
    {
        self.cx.head(self.cx.ty(value)) == Head::Never
    }

    /// Whether it is a `&` to what may dereference to the target of `value`.
    fn may_lend(&self, ty: Ty, value: Expr) -> bool
        requires { HasTy self.now.cx ty × HasExpr self.now.cx value }
    {
        let Some((Access::Shared, owner)) = self.cx.as_reference(ty) else {
            return false;
        };
        if self.is_wide(value) {
            return self.cx.head(owner) == Head::Array || self.has_contents(owner);
        }
        matches!(self.cx.head(self.cx.ty(value)), Head::Named(_))
            && self.cx.unknown_kind(owner).is_none()
            && self.candidate(LangItem::DerefUnsized, owner).is_some()
    }

    /// A form that no way out reaches has the type `!`.
    pub(super) fn joined(&self, join: Join) -> Ty
        requires { HasTy self.now.cx join.ty }
        ensures { HasTy self.now.cx result }
    {
        if join.is_reached {
            join.ty
        } else {
            self.cx.never()
        }
    }
}

fn coerces_to_raw(from: Head, to: Head) -> bool {
    matches!(
        (from, to),
        (Head::Reference(_), Head::Pointer { .. })
            | (Head::Pointer { is_mutable: true }, Head::Pointer { is_mutable: false })
    )
}
