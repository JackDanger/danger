// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call where the caller's or the callee's clause has `bounds-end` or `bounds-panic`.
//!
//! The step between the two functions' bounds is proved as it is for a mark, so no goal has to look inside one.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Node};

impl<'a> Builder<'a> {
    /// The callee's `total_if`.
    pub(super) fn ends_by_named_bounds(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Option<Expr<'a>> {
        let (x, name) = (self.exprs, format!("{name}-ends"));
        let (step, own) = self.step_between_bounds(called, decoded, "total_if")?;

        if !names_bounds(called, "total_if") {
            let asked = self.ask_if_total(&name, own?);
            return Some(x.add(Node::Let(x.common("total"), asked, step)));
        }

        let claim = self.clause(called.function, "total_if", &called.arguments, values);
        let theirs = self.clause(
            called.function,
            "bounds-total_if",
            &called.arguments,
            values,
        );
        let (given, step) = match own {
            Some(own) => (self.entails(own, theirs), x.function(&["total"], step)),
            None => (theirs, step),
        };
        let claim = self.entails(given, claim);
        Some(x.apply(self.ask_if_total(&name, claim), &[step]))
    }

    /// That `cause`, which is the callee's `panics_only_if`, gives the caller's.
    pub(super) fn panics_by_named_bounds(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
        cause: Typed<'a>,
    ) -> Option<Expr<'a>> {
        let x = self.exprs;
        let (step, own) = self.step_between_bounds(called, decoded, "panics_only_if")?;

        if !names_bounds(called, "panics_only_if") {
            let from_own = self.ask_passes_panic(name, own?);
            return Some(x.function(&["cause"], x.apply(from_own, &[step])));
        }

        let (function, whole) = (called.function, self.own_clause("panics_only_if", None));
        let theirs = self.clause(function, "bounds-panics_only_if", &called.arguments, values);
        let given = self.entails(theirs, own.unwrap_or(whole));
        let claim = self.entails(given, self.entails(cause, whole));
        let asked = self.ask(&format!("{name}-allowed"), claim);
        // Lowering a written clause applies this λ, so it needs its type.
        let typed = [given.of_models(x), x.function(&["cause"], step)];
        Some(x.apply(asked, &[x.call("as_typed", &typed)]))
    }

    /// It comes with the caller's own `bounds-end` or `bounds-panic`, if it needs that.
    fn step_between_bounds(
        &mut self,
        called: &Called<'a>,
        decoded: &[Expr<'a>],
        keyword: &str,
    ) -> Option<(Expr<'a>, Option<Typed<'a>>)> {
        if self.is_inherited() {
            return None;
        }
        if names_bounds(called, keyword)
            && let Some(step) = self.as_for_a_mark(called, decoded, keyword)
        {
            return Some((step, None));
        }
        if !self.own.summary().names_bounds(keyword) {
            return None;
        }

        self.calling.is_at_named_bounds = true;
        let step = self.as_for_a_mark(called, decoded, keyword);
        self.calling.is_at_named_bounds = false;
        Some((
            step?,
            Some(self.own_clause(&format!("bounds-{keyword}"), None)),
        ))
    }

    fn as_for_a_mark(
        &mut self,
        called: &Called<'a>,
        decoded: &[Expr<'a>],
        keyword: &str,
    ) -> Option<Expr<'a>> {
        let cause = self.exprs.the("cause");
        match (keyword == "total_if", names_bounds(called, keyword)) {
            (true, true) => self.bounds_end(called),
            (true, false) => self.always_ends(called, decoded),
            (false, true) => self.bounds_panic(called, cause),
            (false, false) => self.passes_panic(called, decoded, cause),
        }
    }

    fn entails(&self, given: Typed<'a>, claim: Typed<'a>) -> Typed<'a> {
        Typed::apply(self.exprs, self.exprs.library("Entails"), &[given, claim])
    }
}

fn names_bounds(called: &Called<'_>, keyword: &str) -> bool {
    called.bound.is_none() && called.function.summary().names_bounds(keyword)
}
