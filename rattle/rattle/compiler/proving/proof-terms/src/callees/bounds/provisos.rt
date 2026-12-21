// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds of a `type Edges<'a> where Self: 'a` hold only at the lifetimes that `Self` outlives.
//!
//! Whoever uses one shows that, and whoever passes an impl may suppose it.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::terms::expr::{Expr, Node};
use statements::{Terms, Value};

/// A bound between lifetimes, under which a need is being shown.
#[derive(Clone, Copy)]
pub(crate) struct Supposed<'a> {
    pub(crate) shorter: Expr<'a>,
    /// It may be a meet.
    pub(crate) longer: Expr<'a>,
    pub(crate) proof: Expr<'a>,
}

/// A list of pairs, in which the second outlives the first.
pub(crate) fn provisos_of<'a>(need: &Need<'a>) -> Option<Expr<'a>> {
    match need {
        Need::Method(_, member) | Need::GenericMethod(_, member) => member.provisos,
        _ => None,
    }
}

impl<'a> Builder<'a> {
    /// Those of one of a callee's bounds, at the lifetimes that are taken next. `terms` is its scope.
    pub(super) fn provisos_asked(
        &mut self,
        terms: &mut Terms<'a>,
        bound: &Value<'a>,
        called: &Called<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (x, mut pairs) = (self.exprs, Vec::new());
        for (shorter, longer) in self.stated(terms.provisos(bound))? {
            let first = self.translate_region(terms, shorter, called, &[]);
            pairs.push(x.pair(first, self.life_at(terms, longer, called)?));
        }
        Ok(if pairs.is_empty() {
            None
        } else {
            Some(x.list(&pairs))
        })
    }

    /// Those of one of the function's own bounds, at the lifetimes that a need has for it.
    pub(crate) fn own_provisos(&mut self, need: &Need<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, mut pairs) = (self.exprs, Vec::new());
        if let Need::Method(witness, _) | Need::GenericMethod(witness, _) = need {
            let (mut terms, value, variables) = self.in_own_scope(witness)?;
            for (shorter, longer) in self.stated(terms.provisos(&value))? {
                let first = self.own_region(&terms, shorter, &variables);
                pairs.push(x.pair(first, self.own_region(&terms, longer, &variables)));
            }
        }
        Ok(x.list(&pairs))
    }

    /// The logic's `AllOutlive` of those.
    pub(crate) fn show_provisos(&mut self, need: &Need<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, provisos, mut proofs) = (self.exprs, self.own_provisos(need)?, Vec::new());
        for pair in &self.keys_in(provisos) {
            if let Node::Pair(shorter, longer) = x.node(*pair) {
                proofs.push(self.show_outlived(shorter, longer)?);
            }
        }
        Ok(x.nested(&proofs, x.unit()))
    }

    /// The variable that has the provisos on the lifetimes that are taken next.
    pub(crate) fn name_of_supposed(&self) -> String {
        format!("supposed-{}", self.calling.described.arguments)
    }

    pub(crate) fn suppose(&mut self, provisos: Expr<'a>) {
        let (x, mut rest) = (self.exprs, self.exprs.the(&self.name_of_supposed()));
        for pair in &self.keys_in(provisos) {
            if let Node::Pair(shorter, longer) = x.node(*pair) {
                let proof = x.field(rest, "0");
                self.calling.described.supposed.push(Supposed {
                    shorter,
                    longer,
                    proof,
                });
            }
            rest = x.field(rest, "1");
        }
    }

    /// A lifetime that these allow, and the proof of that.
    pub(crate) fn one_allowed(&mut self, provisos: Expr<'a>) -> Result<[Expr<'a>; 2], Unsupported> {
        let (x, mut lives) = (self.exprs, Vec::new());
        let (mut one, mut proofs) = (x.list(&[]), Vec::new());
        for pair in &self.keys_in(provisos) {
            if let Node::Pair(_, longer) = x.node(*pair) {
                one = x.call("meet_of", &[longer, one]);
                lives.push(longer);
            }
        }
        for longer in lives {
            proofs.push(self.show_outlived(one, longer)?);
        }
        Ok([one, x.nested(&proofs, x.unit())])
    }
}
