// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The source numbers a tuple's fields straight through, but a long one keeps its later fields in inner
//! tuples. A literal still lists all its fields, and elaboration nests their values.

ghost { from Rattle.typeck.specs.Ids use Column, Grows, HasExpr, HasRun, HasTy };
ghost { from RattleLemmas.Options use IfSome };

use crate::checker::Checker;
use crate::{Expr, ExprKind, Pattern, PatternKind, Run};
use base::{SmallVec, Span, checked};
use limits::TUPLE_WIDTH;
use types::Ty;

impl Checker<'_> {
    /// It is a flaw if there is no such field.
    pub(crate) fn type_of_field(&self, tuple: Ty, position: usize) -> Ty
        requires { HasTy self.now.cx tuple }
        ensures { HasTy self.now.cx result }
    {
        let (mut row, mut index) = (tuple, position);
        while index >= TUPLE_WIDTH
            && let Some(rest) = self.cx.rest_of_tuple(row)
        {
            (row, index) = (rest, index - TUPLE_WIDTH);
        }
        self.cx.child(row, index)
    }

    pub(crate) fn field_of_tuple(&mut self, span: Span, tuple: Expr, position: u32) -> Option<Expr>
        requires { HasExpr self.old.cx tuple }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let (mut row, mut index) = (tuple, position);
        while index >= TUPLE_WIDTH as u32
            && let Some(rest) = self.cx.rest_of_tuple(self.cx.ty(row))
        {
            row = self
                .cx
                .add(ExprKind::Field(row, TUPLE_WIDTH as u32), rest, span);
            index -= TUPLE_WIDTH as u32;
        }
        let &ty = self.cx.children(self.cx.ty(row)).get(index as usize)?;
        Some(self.cx.add(ExprKind::Field(row, index), ty, span))
    }

    /// Gathers the later fields' patterns, which are in order, into patterns for the inner tuples.
    pub(crate) fn nest_subpatterns(&mut self, span: Span, whole: Ty, written: Run) -> Run
        requires { HasTy self.old.cx whole × HasRun self.old.cx Column.subpatterns written }
        ensures { Grows self.old.cx self.new.cx × HasRun self.new.cx Column.subpatterns result }
    {
        if self.cx.rest_of_tuple(whole).is_none() {
            return written;
        }

        let rows = self.cx.tuple_rows(whole);
        let mut left = SmallVec::from_slice(self.cx.subpatterns(written));
        for level in (1..rows.len()).rev() {
            let first = checked::to_u32(level.saturating_mul(TUPLE_WIDTH));
            let (start, mut row) = (start_of(left.as_slice(), first), SmallVec::new());
            for &(position, pattern) in &left.as_slice()[start..] {
                row.push((position.saturating_sub(first), pattern));
            }
            if row.is_empty() {
                continue;
            }
            let kind = PatternKind::Construct(0, self.cx.add_subpatterns(row.as_slice()));
            let inner = self.cx.add_pattern(kind, rows.as_slice()[level], span);
            left.truncate(start);
            left.push((first, inner));
        }
        self.cx.add_subpatterns(left.as_slice())
    }
}

/// Where the entries at this position or a later one start.
fn start_of(entries: &[(u32, Pattern)], first: u32) -> usize
    ensures { result ≤ length entries.now }
{
    let mut start = entries.len();
    while start > 0 && entries[start - 1].0 >= first {
        start -= 1;
    }
    start
}
