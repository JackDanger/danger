// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dereferencing a place over and over.

ghost { from Rattle.typeck.specs.Ids use Grows, HasAnyTy, HasError, HasExpr, HasTy };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfErr };

use super::Checker;
use crate::context::Context;
use crate::{Error, Expr};
use limits::Limit;
use types::{Head, LangItem, Ty};

/// The steps so far that could be part of an endless chain.
#[derive(Clone, Copy)]
pub(super) struct Derefs {
    count: u32,
    /// How many of them led to a type with a new argument. The others end or repeat, though
    /// reordered arguments may take very long to.
    growing: u32,
    /// The type at the last step whose count is a power of two. The gaps between those double, so a
    /// chain that goes in a circle soon comes back to its mark.
    mark: Option<Ty>,
}

impl Derefs {
    pub(super) fn new() -> Self
        ensures { result.mark ≡ None }
    {
        Derefs {
            count: 0,
            growing: 0,
            mark: None,
        }
    }

    /// Adds a step from this type.
    fn add(&mut self, cx: &Context<'_>, from: Ty, may_grow: bool) -> Result<(), Error>
        requires { HasAnyTy cx.now self.old.mark × HasTy cx.now from }
        ensures { HasAnyTy cx.now self.new.mark × IfErr result (HasError cx.now) }
    {
        if matches!(self.mark, Some(mark) if cx.are_equal(mark, from)) {
            return Err(Error::CircularDeref);
        }
        self.growing = self.growing.saturating_add(may_grow as u32);
        if self.growing > cx.search_depth() || self.count >= cx.items().limits().max_type_size() {
            cx.give_up();
            return Err(Error::Reached(Limit::SearchDepth));
        }

        self.count = self.count.saturating_add(1);
        if self.count.is_power_of_two() {
            self.mark = Some(from);
        }
        Ok(())
    }
}

impl Checker<'_> {
    /// The next automatic dereference. An endless chain ends with an error.
    pub(super) fn next_deref(&mut self, derefs: &mut Derefs, place: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx place × HasAnyTy self.old.cx derefs.old.mark }
        ensures {
            Grows self.old.cx self.new.cx
            × IfSome result (HasExpr self.new.cx)
            × HasAnyTy self.new.cx derefs.new.mark
        }
    {
        let next = self.autoderef(place)?;
        if let Err(error) = self.count_deref(derefs, self.cx.ty(place), self.cx.ty(next)) {
            return Some(self.reject(self.cx.span(place), error));
        }
        Some(next)
    }

    fn count_deref(&self, derefs: &mut Derefs, from: Ty, to: Ty) -> Result<(), Error>
        requires { HasTy self.now.cx from × HasTy self.now.cx to × HasAnyTy self.now.cx derefs.old.mark }
        ensures { HasAnyTy self.now.cx derefs.new.mark × IfErr result (HasError self.now.cx) }
    {
        if self.is_child(to, from) {
            return Ok(());
        }
        derefs.add(&self.cx, from, self.has_new_child(to, from))
    }

    /// Whether dereferencing a `from`, once or more, may give this type. It only asks, so no impl on the way
    /// decides a type. An endless chain counts, and is an error where it is used.
    pub(super) fn derefs_to(&mut self, mut from: Ty, target: Ty) -> bool
        requires { HasTy self.old.cx from × HasTy self.old.cx target }
        ensures { Grows self.old.cx self.new.cx }
    {
        let mut derefs = Derefs::new();
        while let Some(next) = self.possible_target(from) {
            if self.cx.may_unify(next, target)
                || self.count_deref(&mut derefs, from, next).is_err()
            {
                return true;
            }
            from = next;
        }
        false
    }

    /// The type that `autoderef` may give.
    fn possible_target(&mut self, ty: Ty) -> Option<Ty>
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        if let Some((_, pointee)) = self.as_reference(ty) {
            return Some(pointee);
        }
        if let Some(pointee) = self.as_shared_pin(ty) {
            return Some(pointee);
        }
        if !matches!(self.cx.head(ty), Head::Named(_) | Head::Parameter(_) | Head::Part(_)) {
            return None;
        }
        let trait_id = self.candidate(LangItem::Deref, ty)?;
        let index = self.output_index(trait_id)?;
        self.solve();
        self.cx.possible_part(trait_id, index, ty)
    }

    fn has_new_child(&self, ty: Ty, from: Ty) -> bool
        requires { HasTy self.now.cx ty × HasTy self.now.cx from }
    {
        for &child in self.cx.children(ty) {
            if !self.is_child(child, from) {
                return true;
            }
        }
        false
    }

    /// Steps to a child aren't counted, since a type is finite.
    fn is_child(&self, ty: Ty, of: Ty) -> bool
        requires { HasTy self.now.cx ty × HasTy self.now.cx of }
    {
        let found = self.cx.resolve(ty);
        for &child in self.cx.children(of) {
            if self.cx.resolve(child) == found {
                return true;
            }
        }
        false
    }
}
