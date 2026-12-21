// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checker's `Handwork`, which is how an opening, or a function that is `async` or does IO, has proofs by hand.

use crate::builder::Builder;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    fn has_handwork(&self) -> bool {
        self.has_the_body()
            && !(self.resources.hands.infos.is_empty() && self.starred_calls_here().is_empty())
    }

    pub(crate) fn declare_handwork(&mut self) -> Expr<'a> {
        let x = self.exprs;
        let (statements, calls) = if self.has_handwork() {
            (self.declare_hand_list(), self.declare_starred_calls())
        } else {
            (x.list(&[]), Vec::new())
        };
        x.value(&[("statements", statements), ("calls", x.list(&calls))])
    }

    /// Declares the claims and each goal, and gives the `HandworkProofs`.
    pub(crate) fn prove_handwork(&mut self, scene: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        if !self.has_handwork() {
            self.declare_claims_of(scene);
            return x.pair(x.unit(), x.unit());
        }

        let scene = self.declare_scene(scene);
        self.declare_starred_goals(scene);
        x.pair(self.declare_hand_goals(scene), self.starred_proofs())
    }
}
