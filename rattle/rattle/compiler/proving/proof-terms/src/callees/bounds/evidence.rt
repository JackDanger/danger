// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs of needs that leave antt no constraint to fill in, since a constraint grows with its witness.

use crate::builder::Builder;
use crate::terms::expr::{Expr, Node};

impl<'a> Builder<'a> {
    /// It proves the logic's `AreSame`.
    pub(crate) fn identity(&self) -> Expr<'a> {
        self.exprs.function(&["same"], self.exprs.the("same"))
    }

    pub(crate) fn never_total(&self) -> Expr<'a> {
        let x = self.exprs;
        let never = x.function(&["this", "never"], x.the("never"));
        x.call("never_total", &[x.the("entry"), never])
    }

    /// The logic's `Shown`, from its `Evidence`.
    pub(crate) fn by_evidence(&self, evidence: Expr<'a>) -> Expr<'a> {
        self.exprs.call("by_evidence", &[evidence])
    }

    fn evidence_in(&self, proof: Expr<'a>) -> Option<Expr<'a>> {
        match self.exprs.node(proof) {
            Node::Apply(rule, evidence) if rule == self.exprs.library("by_evidence") => Some(
                evidence,
            ),
            _ => None,
        }
    }

    /// The logic's `ForEach`, from a proof of each need.
    pub(crate) fn each_evidence(&self, shown: &[Expr<'a>]) -> Expr<'a> {
        let (x, mut each) = (self.exprs, Vec::new());
        for proof in shown {
            each.push(match self.evidence_in(*proof) {
                Some(evidence) => evidence,
                None => match self.own_evidence(*proof) {
                    Some(evidence) => evidence,
                    None => x.call("from_rule", &[*proof]),
                },
            });
        }
        x.nested(&each, x.unit())
    }

    /// The same as `each_shown`, which tells antt sooner what each one shows.
    pub(crate) fn all_in_turn(&self, shown: &[Expr<'a>]) -> Expr<'a> {
        if !self.keeps_numbers {
            return self.each_shown(shown);
        }
        let mut all = self.exprs.library("no_constraints");
        for &it in shown.iter().rev() {
            all = self.exprs.call("and_constraints", &[it, all]);
        }
        all
    }

    /// One proof of all of the needs that these show.
    pub(crate) fn each_shown(&self, shown: &[Expr<'a>]) -> Expr<'a> {
        self.exprs.call("each_shown", &[self.each_evidence(shown)])
    }

    /// A fact holds however its constraint is relaxed, and evidence of one already says so.
    pub(crate) fn relaxed_fact(&self, shown: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        match shown {
            [proof] if self.evidence_in(*proof).is_some() => *proof,
            _ => x.apply(x.call("relaxed_fact", shown), &[x.refl()]),
        }
    }
}
