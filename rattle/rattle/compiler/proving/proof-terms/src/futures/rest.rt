// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! "rest" in an `async fn`. A future's type can't hold a formula, so it starts anew after each `await`.

use super::Items;
use crate::Role;
use crate::builder::Builder;
use crate::handles::{Point, Statement};
use crate::terms::expr::{Expr, Node};

impl<'a> Builder<'a> {
    /// Gives it up before a statement that awaits, so that all the paths through that one agree.
    pub(crate) fn leave_rest_before(&mut self, point: Point<'a>) {
        if !self.is_async() || !self.has_the_body() || !self.holds_a_rest() {
            return;
        }
        for inner in point.whole().points() {
            if matches!(self.function.statement(inner), Statement::Await(..)) {
                return self.start_rest();
            }
        }
    }

    /// The author's `NAME-rest`, whose type is `family` of the generics. It is given at this function's.
    pub(crate) fn rest_of_future(
        &mut self,
        items: &Items<'a>,
        name: &str,
        family: Expr<'a>,
    ) -> Expr<'a> {
        let (x, name) = (self.exprs, format!("{name}-rest"));
        let stated = x.global(&self.modules.invariants, &self.written_name(&name));
        let formula = x.add(Node::LetInstance(x.the("declarations"), stated));

        let ty = x.apply(family, &[self.future_generics(items)]);
        self.declare(
            &format!("{name}-check"),
            Role::Check,
            x.pi(x.common("declarations"), x.library("Declarations"), ty),
            x.function(&["declarations"], formula),
        );
        x.apply(formula, &[x.the("generics")])
    }
}
