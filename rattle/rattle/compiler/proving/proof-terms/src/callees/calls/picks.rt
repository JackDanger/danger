// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's ghosts, where the author picks them from all of the function's arguments.
//!
//! A callee is fixed before any borrow's last value is, so it is a goal that the pick reads none.

use crate::Role;
use crate::builder::Builder;
use crate::callees::ghosts::Pick;
use crate::ownership::values::Typed;
use crate::terms::expr::{Braces, Expr};

impl<'a> Builder<'a> {
    /// Giving it apart from the function's `given` is what asks for that.
    pub(crate) fn is_picked_apart(&self, name: &str) -> bool {
        !self.is_async() && self.is_declared(&format!("{}-{name}", self.name))
    }

    pub(crate) fn pick_apart(&mut self, name: &str, ty: Expr<'a>) -> Pick<'a> {
        let (x, mut fields) = (self.exprs, Vec::new());
        let (mut values, mut decoded) = (Vec::new(), Vec::new());
        for it in &self.state.parameters {
            let field = self.parameter_name(it.variable);
            fields.push((x.fresh(&field), it.original.ty));
            decoded.push((x.common(&field), it.original.decoded));
            values.push((field, it.original.typed));
        }

        let given = self.declare_given_apart(name, &fields, ty);
        let of_decoded = x.apply(given, &[x.record(Braces::Value, &decoded)]);
        let on_models = self.declare_on_models(name, ty, of_decoded);
        let is_settled = self.ask_pick_settled(name, on_models);

        let (declarations, arguments) = (x.the("declarations"), x.the("arguments"));
        let any_ends = x.constantly(arguments);
        let stated = Typed::apply(x, given, &[Typed::record(x, &values)]);
        let steps = [
            x.apply(is_settled, &[declarations, any_ends, x.ends(), arguments]),
            x.along(stated.path),
        ];

        let mut pick = Pick::fixed(stated.term);
        pick.known = Typed {
            term: stated.term,
            path: x.on(x.apply(self.of_paths("◌∙◌"), &steps)),
        };
        pick.at_entry = x.apply(on_models, &[declarations, any_ends, arguments]);
        pick
    }

    /// The pick as a function of the declarations, the last values and the arguments' model.
    fn declare_on_models(&mut self, name: &str, mut ty: Expr<'a>, body: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let mut body = x.function(&["declarations", "ends", "arguments"], body);
        if !self.is_generic() {
            body = x.given("generics", self.no_generics(), body);
        }
        ty = x.arrow(x.library("Model"), ty);
        ty = x.arrow(x.library("Ends"), ty);
        ty = x.arrow(x.library("Declarations"), ty);
        self.declare_plain(&format!("{name}-on_models"), Role::Abbreviation, ty, body)
    }

    fn ask_pick_settled(&mut self, name: &str, on_models: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let (declarations, arguments) = (x.the("declarations"), x.the("arguments"));
        let sides = [
            x.apply(on_models, &[declarations, x.ends(), arguments]),
            x.apply(on_models, &[declarations, x.the("other"), arguments]),
        ];
        let mut claim = x.apply(self.of_paths("◌≡◌"), &sides);
        claim = x.pi(x.common("arguments"), x.library("Model"), claim);
        claim = x.pi(x.common("other"), x.library("Ends"), claim);
        claim = x.pi(x.common("ends"), x.library("Ends"), claim);
        claim = x.pi(x.common("declarations"), x.library("Declarations"), claim);

        let proof = self.add_goal(&format!("{name}-settled"), claim, None);
        let computes = x.function(&["declarations", "ends", "other", "arguments"], x.refl());
        self.set_default_answer(self.asked.goals.len().saturating_sub(1), computes);
        proof
    }

    fn of_paths(&self, name: &str) -> Expr<'a> {
        self.import(&quote::cite("std", "Path", name), &[])
    }
}
