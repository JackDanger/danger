// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The certificates of an `async fn`'s four functions, as in the checker's `Async/Function.antt`.

use super::awaits::{PENDING, READY, polled};
use crate::builder::{Builder, Holes};
use crate::handles::Coroutine;
use crate::terms::expr::{Expr, Node, count, plus};
use crate::{Role, Unsupported};
use statements::stated_lifetime;
use types::Lifetime;

impl<'a> Builder<'a> {
    fn hides_own_type(&self) -> Expr<'a> {
        let x = self.exprs;
        x.apply(
            self.hiding_rule(),
            &[
                x.the("entry"),
                self.own_future(),
                x.refl(),
                x.refl(),
                x.refl(),
            ],
        )
    }

    /// Declares the claims, and gives the fields of a `SceneCertificate` that they come from.
    fn plain_calls(&mut self, scene: Expr<'a>) -> [Expr<'a>; 4] {
        let (x, (callees, described)) = (self.exprs, self.declare_callees());
        let handwork = self.declare_handwork();
        let parts = [x.the("entry"), self.own_future(), callees, handwork];
        let hand_proofs = self.prove_handwork(x.apply(scene, &parts));
        [callees, described, handwork, hand_proofs]
    }

    fn scene_certificate(
        &mut self,
        calls: [Expr<'a>; 4],
        pointer_size: Expr<'a>,
        type_laws: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, entry, function) = (self.exprs, self.exprs.the("entry"), self.own_future());
        let [callees, described, handwork, hand_proofs] = calls;
        self.declare_inner(
            "cuts",
            Role::Abbreviation,
            x.call("Table", &[x.library("Cut")]),
            x.apply(x.field(function, "cuts"), &[x.the("arguments")]),
        );

        // The future's lifetimes follow the method's own.
        let (declared, mut lasts) = (
            self.own.seen.item().generics().lifetimes().len(),
            Vec::new(),
        );
        let first = declared.saturating_sub(self.is_early.len());
        for index in 0..count(self.is_early.len()) {
            lasts.push(match stated_lifetime(self.own.item().get(), index) {
                Lifetime::Declared(stated) => {
                    let position = x.number(plus(count(first), stated));
                    x.call("region_lasts", &[entry, position])
                }
                _ => x.library("within_static"),
            });
        }
        for index in declared..declared.saturating_add(self.hidden_slots.len()) {
            lasts.push(x.call("region_lasts", &[entry, x.number(count(index))]));
        }

        Ok(x.value(&[
            ("hidden", self.hides_own_type()),
            ("callees", callees),
            ("hands", handwork),
            ("pointer_size", pointer_size),
            ("type_laws", self.with_account_laws(type_laws)),
            ("described", described),
            ("lasts", x.nested(&lasts, x.unit())),
            ("bounds", self.bound_proofs()?),
            ("hand_proofs", hand_proofs),
            ("has_slots", x.refl()),
            ("finds_tag", x.refl()),
            ("keeps", x.constantly(x.refl())),
            ("fits", x.refl()),
        ]))
    }

    pub(super) fn prove_poll(
        &mut self,
        future: types::DataRef<'a>,
        start: Holes,
        type_laws: Expr<'a>,
    ) -> Result<(), Unsupported> {
        let x = self.exprs;
        let ensured = x.lifted(polled(x, x.the("advances"), x.the("reached")));
        let ensured = x.function(&["ends", "advances", "reached"], ensured);
        let (mut locking, calls) = if self.takes_locks() {
            let (none, no_proofs) = (x.list(&[]), x.pair(x.unit(), x.unit()));
            let no_hands = x.value(&[("statements", none), ("calls", none)]);
            let function = self.own_future();
            let fields = self.locking_poll_fields(function);
            (fields, [none, x.unit(), no_hands, no_proofs])
        } else {
            (Vec::new(), self.plain_calls(x.library("poll_scene")))
        };
        let certificate = x.value(&[
            ("pins", x.call("pins_in", &[self.own_givens(), x.refl()])),
            (
                "scene",
                self.scene_certificate(calls, self.pointer_size(), type_laws)?,
            ),
            ("accepted", x.library("no_refusal")),
            ("is_its_code", x.refl()),
            ("takes", x.constantly(x.refl())),
            ("polls", x.constantly(x.constantly(x.refl()))),
            ("sends", self.keeps_to_rule(future)?),
            ("if_late", self.late_panic()),
            ("if_pending", ensured),
            ("if_ready", x.constantly(ensured)),
            (
                "start",
                x.function(
                    &["ends", "required"],
                    x.add(Node::LemmaProof(0, x.at(start.proof))),
                ),
            ),
            ("answers", x.at(start.lemmas)),
        ]);
        if self.takes_locks() {
            let (entry, function) = (x.the("entry"), self.own_future());
            let ty = x.call(
                "LockingPollCertificate",
                &[entry, function, x.the("tracker")],
            );
            let theorem = x.call(
                "by_locking_polls",
                &[entry, x.function(&["tracker"], function)],
            );
            locking.push(("polls", certificate));
            return Ok(self.declare_lemma(ty, theorem, x.value(&locking)));
        }
        Ok(self.declare_certified(
            x.library("PollCertificate"),
            x.library("by_polling"),
            certificate,
        ))
    }

    pub(super) fn prove_drop(
        &mut self,
        start: Holes,
        type_laws: Expr<'a>,
    ) -> Result<(), Unsupported> {
        let x = self.exprs;
        let calls = self.plain_calls(x.library("drop_scene"));
        let certificate = x.value(&[
            ("scene", self.scene_certificate(calls, x.unit(), type_laws)?),
            ("accepted", x.library("no_refusal")),
            ("is_its_code", x.refl()),
            ("takes", x.refl()),
            (
                "ensures",
                x.function(&["ends", "result", "fact"], x.lifted(x.the("fact"))),
            ),
            (
                "start",
                x.function(
                    &["ends", "required"],
                    x.add(Node::LemmaProof(0, x.at(start.proof))),
                ),
            ),
            ("answers", x.at(start.lemmas)),
            ("cancels", x.nested(&self.polling.cancels, x.unit())),
        ]);
        Ok(self.declare_certified(
            x.library("DropCertificate"),
            x.library("by_canceling"),
            certificate,
        ))
    }

    pub(super) fn prove_finish(&mut self) {
        let x = self.exprs;
        let certificate = x.value(&[
            ("hidden", self.hides_own_type()),
            ("is_its_code", x.refl()),
            ("takes", x.refl()),
            ("is_plain", x.refl()),
            ("gives", x.refl()),
            (
                "requires",
                x.function(&["ends", "fact"], x.lowered(x.the("fact"))),
            ),
            ("ensures", x.constantly(x.lifted(x.unit()))),
        ]);
        self.declare_certified(
            x.library("FinishCertificate"),
            x.library("by_finishing"),
            certificate,
        );
    }

    pub(super) fn prove_create(
        &mut self,
        coroutine: Coroutine<'a>,
        is_linear: bool,
        limits_panics: bool,
        sends: Expr<'a>,
    ) {
        let (x, poll) = (self.exprs, self.plain_type(coroutine.poll()));
        let models = x.field(x.field(x.the("entry"), "arguments"), "models");
        let made = [
            self.own_future(),
            x.ends(),
            models,
            x.truth(limits_panics),
            self.logic_name("output_of"),
            self.constructor(&poll, PENDING),
            x.refl(),
        ];

        let mut kept = vec![(
            "promises",
            x.apply(
                x.call("made_promises", &made),
                &[self.constructor(&poll, READY), x.constantly(x.refl())]
            )
        )];
        if !is_linear {
            kept.push(("cancels", x.call("made_cancels", &made)));
        }

        let certificate = x.value(&[
            ("hidden", self.hides_own_type()),
            ("has_slots", x.refl()),
            ("is_its_code", x.refl()),
            ("takes", x.refl()),
            ("is_plain", x.refl()),
            ("gives", x.constantly(x.refl())),
            ("sends", sends),
            ("requires", x.function(&["ends", "fact"], x.the("fact"))),
            ("ensures", x.function(&["ends"], x.value(&kept))),
        ]);
        self.declare_certified(
            x.library("CreateCertificate"),
            x.library("by_creating"),
            certificate,
        );
    }

    fn declare_certified(&mut self, ty: Expr<'a>, theorem: Expr<'a>, certificate: Expr<'a>) {
        let (x, at) = (self.exprs, [self.exprs.the("entry"), self.own_future()]);
        self.declare_lemma(x.apply(ty, &at), x.apply(theorem, &at), certificate);
    }
}
