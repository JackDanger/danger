// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a long array of numbers from a static, in place of a store for each element.

ghost { from Rattle.typeck.specs.Ids use Grows, HasExpr };

use crate::checker::Checker;
use crate::{Computing, Expr, ExprKind};
use std::collections::HashSet;
use types::Head;
use walk::Preorder;

impl Checker<'_> {
    /// An outer array comes after its rows, so this goes backward.
    pub(crate) fn promote_long_arrays(&mut self)
        ensures { Grows self.old.cx self.new.cx }
    {
        let mut promoted = self.promoted_parts();
        for index in (0..self.cx.len()).rev() {
            self.promote_if_long(index, &mut promoted);
        }
    }

    fn promote_if_long(&mut self, index: u32, promoted: &mut HashSet<u32>)
        ensures { Grows self.old.cx self.new.cx }
    {
        if index >= self.cx.len() {
            return;
        }
        let array = self.cx.nth(index);
        if self.is_long_array(array)
            && !promoted.contains(&index)
            && !self.is_in_const_block(self.cx.span(array))
            && self.is_plain(array, Computing::Nothing)
        {
            self.add_parts(index, promoted);
            self.copy_from_static(array);
        }
    }

    /// A proof can read any static of these types.
    fn is_long_array(&self, expr: Expr) -> bool
        requires { HasExpr self.now.cx expr }
    {
        let ExprKind::Construct(_, elements) = self.cx.kind(expr) else {
            return false;
        };
        self.cx.fields(elements).len() as u64 >= limits::MIN_COPIED_ELEMENTS
            && self.has_only_numbers(expr)
    }

    fn has_only_numbers(&self, expr: Expr) -> bool
        requires { HasExpr self.now.cx expr }
    {
        let mut parts = Preorder::new(self.cx.ty(expr));
        while let Some(part) = parts.next() {
            if !matches!(
                self.cx.head(part),
                Head::Scalar(_) | Head::Number(_) | Head::Tuple | Head::Array
            ) {
                return false;
            }
            parts.enter(self.cx.children(part));
        }
        true
    }

    /// It stays a value, so that borrowing it mutably borrows a copy.
    fn copy_from_static(&mut self, array: Expr)
        requires { HasExpr self.old.cx array }
        ensures { Grows self.old.cx self.new.cx }
    {
        let place = self.cx.add(self.cx.kind(array), self.cx.ty(array), self.cx.span(array));
        self.replace_by_static(place);
        self.cx.set_kind(array, ExprKind::Value(place));
    }

    /// What is in a static's value already.
    fn promoted_parts(&self) -> HashSet<u32> {
        let mut all = HashSet::new();
        for index in self.cx.promoted_values() {
            self.add_parts(index, &mut all);
        }
        all
    }

    fn add_parts(&self, index: u32, all: &mut HashSet<u32>) {
        if index >= self.cx.len() {
            return;
        }
        let mut parts = Preorder::new(self.cx.nth(index));
        while let Some(part) = parts.next() {
            all.insert(part.0);
            self.enter_operands(&mut parts, part);
        }
    }
}
