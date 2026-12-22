// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Visiting the patterns in a pattern, or the expressions in an expression, from left to right.
//! The caller says which parts of each come next.

ghost { from Rattle.typeck.specs.Ids use Column, HasExpr, HasPattern, HasPatternKind, HasRun, Ids };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use std::marker::Model;
use typeck::{ClosedTree, Expr, Pattern, PatternKind, Run};
use walk::Preorder;

#[derive(Drop)]
pub(crate) struct Patterns<'a> {
    tree: &'a ClosedTree<'a>,
    /// The flag marks a binding whose `@` has been visited.
    waiting: Preorder<(Pattern, bool)>,
    ghost invariant: {
        All (λ x. HasPattern tree.now x.0) waiting
    },
}

impl<'a> Model for Patterns<'a> {
    ghost Value = { Ids };

    ghost Patterns = {
        λ tree waiting. tree.now
    };
}

impl<'a> Patterns<'a> {
    #[inline]
    pub fn new(tree: &'a ClosedTree<'a>, root: Pattern) -> Self
        requires { HasPattern tree.now root }
        ensures { result ≡ tree.now }
    {
        Patterns {
            tree,
            waiting: Preorder::new((root, false)),
        }
    }

    pub fn over(tree: &'a ClosedTree<'a>, roots: Run) -> Self
        requires { HasRun tree.now Column.subpatterns roots }
        ensures { result ≡ tree.now }
    {
        let mut walk = Patterns {
            tree,
            waiting: Preorder::empty(),
        };
        walk.enter(roots);
        walk
    }

    #[inline]
    pub fn next(&mut self) -> Option<(Pattern, PatternKind)>
        ensures same { self.new ≡ self.old }
        ensures typed {
            IfSome result (λ it. HasPattern self.old it.0 × HasPatternKind self.old it.1)
        }
    {
        let (pattern, is_again) = self.waiting.next()?;
        let kind = match self.tree.pattern_kind(pattern) {
            PatternKind::Binding(variable, mode, _) if is_again => PatternKind::Binding(
                variable, mode, None,
            ),
            kind => kind,
        };
        Some((pattern, kind))
    }

    /// This one comes next.
    #[inline]
    pub fn push(&mut self, pattern: Pattern)
        requires { HasPattern self.old pattern }
        ensures { self.new ≡ self.old }
    {
        self.waiting.push((pattern, false));
    }

    /// These come next, in order.
    #[inline]
    pub fn enter(&mut self, parts: Run)
        requires { HasRun self.old Column.subpatterns parts }
        ensures { self.new ≡ self.old }
    {
        for &(_, part) in self.tree.subpatterns(parts).iter().rev() {
            self.push(part);
        }
    }

    /// For `x @ inner`, `inner` comes next, and then the binding as a plain `x`.
    pub fn enter_binding(&mut self, binding: Pattern, inner: Pattern)
        requires { HasPattern self.old binding × HasPattern self.old inner }
        ensures { self.new ≡ self.old }
    {
        self.waiting.push((binding, true));
        self.push(inner);
    }
}

#[derive(Drop)]
pub(crate) struct Exprs<'a> {
    tree: &'a ClosedTree<'a>,
    waiting: Preorder<Expr>,
    ghost invariant: {
        All (HasExpr tree.now) waiting
    },
}

impl<'a> Model for Exprs<'a> {
    ghost Value = { Ids };

    ghost Exprs = {
        λ tree waiting. tree.now
    };
}

impl<'a> Exprs<'a> {
    #[inline]
    pub fn new(tree: &'a ClosedTree<'a>, root: Expr) -> Self
        requires { HasExpr tree.now root }
        ensures { result ≡ tree.now }
    {
        Exprs {
            tree,
            waiting: Preorder::new(root),
        }
    }

    #[inline]
    pub fn next(&mut self) -> Option<Expr>
        ensures same { self.new ≡ self.old }
        ensures typed { IfSome result (HasExpr self.old) }
    {
        self.waiting.next()
    }

    /// This one comes next.
    #[inline]
    pub fn push(&mut self, expr: Expr)
        requires { HasExpr self.old expr }
        ensures { self.new ≡ self.old }
    {
        self.waiting.push(expr);
    }

    #[inline]
    pub fn enter_both(&mut self, first: Expr, second: Expr)
        requires { HasExpr self.old first × HasExpr self.old second }
        ensures { self.new ≡ self.old }
    {
        self.push(second);
        self.push(first);
    }

    pub fn enter_fields(&mut self, fields: Run)
        requires { HasRun self.old Column.fields fields }
        ensures { self.new ≡ self.old }
    {
        for &(_, field) in self.tree.fields(fields).iter().rev() {
            self.push(field);
        }
    }

    pub fn enter_bodies(&mut self, arms: Run)
        requires { HasRun self.old Column.arms arms }
        ensures { self.new ≡ self.old }
    {
        for arm in self.tree.arms(arms).iter().rev() {
            self.push(arm.body());
        }
    }
}
