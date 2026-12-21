// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls and exchanges inside an opening, whose laws depend on the kind of function around it.

use crate::builder::Builder;
use crate::terms::expr::Expr;

#[derive(Clone, Copy)]
pub(crate) struct InnerCalls<'a> {
    /// The checker's `InnerCalls`.
    pub(crate) clauses: Expr<'a>,
    ordinary: Described<'a>,
    /// Those that do IO, or change the account.
    with_ghost: Described<'a>,
    handwork: Expr<'a>,
}

/// A list of callees, and the proof that the table describes them.
#[derive(Clone, Copy)]
pub(super) struct Described<'a> {
    pub(super) list: Expr<'a>,
    pub(super) proof: Expr<'a>,
}

impl<'a> Builder<'a> {
    /// The ghost variables' types, which mean the same in every scope.
    pub(crate) fn ghost_types(&self) -> Vec<Expr<'a>> {
        let mut all = self.rest_types();
        if self.takes_locks() {
            all.push(self.exprs.at(self.resources.lock_tables.debts_type));
        } else if self.does_io() {
            all.push(self.exprs.at(self.resources.io_tables.trace_type));
        }
        all
    }

    pub(crate) fn inner_calls(&mut self, list: Expr<'a>, proof: Expr<'a>) -> InnerCalls<'a> {
        let (x, givens, handwork) = (self.exprs, self.own_givens(), self.declare_handwork());
        let (clauses, with_ghost) = if self.takes_locks() {
            let changing = self.declare_changing();
            (
                x.call("locking_calls", &[givens, list, x.list(&[]), changing.list]),
                changing,
            )
        } else {
            let with_io = self.declare_io_callees();
            let others = x.call("all_io_clauses", &[givens, with_io.list]);
            (
                x.call("usual_calls", &[givens, list, handwork, others]),
                with_io,
            )
        };
        InnerCalls {
            clauses,
            ordinary: Described { list, proof },
            with_ghost,
            handwork,
        }
    }

    /// Declares the scope's claims and the author's goals, and gives its `CallLaws`.
    pub(crate) fn inner_laws(&mut self, calls: InnerCalls<'a>, scene: Expr<'a>) -> Expr<'a> {
        let (x, givens, by_hand) = (self.exprs, self.own_givens(), self.prove_handwork(scene));
        if self.takes_locks() {
            return self.ledger_laws(calls, scene);
        }

        let (ordinary, with_io, mut io_laws) = (calls.ordinary, calls.with_ghost, x.unit());
        if self.does_io() {
            let (allowed, trace_type) = (
                self.allowed_events(),
                x.at(self.resources.io_tables.trace_type),
            );
            let given = x.call(
                "io_laws",
                &[givens, scene, x.refl(), allowed, trace_type, x.refl()],
            );
            io_laws = x.apply(given, &[with_io.list, with_io.proof]);
        }
        let others = x.call("all_io_clauses", &[givens, with_io.list]);
        let given = x.call(
            "usual_laws",
            &[givens, ordinary.list, calls.handwork, others, scene],
        );
        x.apply(given, &[x.refl(), ordinary.proof, by_hand, io_laws])
    }

    fn ledger_laws(&self, calls: InnerCalls<'a>, scene: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let parts = x.value(&[
            ("scene", scene),
            ("callees", calls.ordinary.list),
            ("changing", calls.with_ghost.list),
            ("account_variable", self.debts_variable()),
            ("account_type", x.at(self.resources.lock_tables.debts_type)),
            ("described", calls.ordinary.proof),
            ("changing_described", calls.with_ghost.proof),
            ("starred", x.refl()),
        ]);
        x.call(
            "ledger_laws",
            &[self.own_givens(), x.the("tracker"), parts, x.unit()],
        )
    }
}
