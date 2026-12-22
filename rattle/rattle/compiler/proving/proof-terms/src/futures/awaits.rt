// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `await`, and what canceling a future runs.
//!
//! To the author an `await` is a call. If the future is an `async fn`'s, goals get that function's
//! clauses, and otherwise what its `reaches` says.

use super::Future;
use crate::builder::{Builder, Holes, State};
use crate::callees::bounds::Called;
use crate::handles::steps::{Rule, Step};
use crate::handles::{Await, Variable};
use crate::ownership::places::UNIT;
use crate::ownership::values::{Typed, Value, mut_value};
use crate::terms::expr::{Braces, Expr, Exprs, Hole, Node};
use crate::terms::instances::Type;
use crate::{Role, Unsupported};
use derivation::Atoms;
use statements::FIRST_ENSURES;
use types::{FunctionRef, LangItem};

// The methods of `Future`.
const POLL: u32 = 0;

const FINISH: u32 = 1;

// The variants of `Poll`.
pub(crate) const PENDING: u32 = 0;

pub(crate) const READY: u32 = 1;

/// What an `async fn` promised of a future. All of these are terms of goals.
#[derive(Clone, Copy)]
pub(crate) struct Promise<'a> {
    /// The future's value, now or after some polls.
    future: Expr<'a>,
    clauses: Expr<'a>,
    /// Its only `ensures`, if that has no name.
    lone: Option<Expr<'a>>,
    /// The call's `ensures`.
    kept: Expr<'a>,
    /// That polling reached this value.
    reached: Expr<'a>,
}

/// One `await`, in the lemma that starts at its label.
#[derive(Clone, Drop)]
struct Waiting<'a> {
    it: Await<'a>,
    ty: Type<'a>,
    poll: Type<'a>,
    first: Value<'a>,
    /// `WasPolled` and `WasAwaited`, for this type.
    was_polled: Expr<'a>,
    was_awaited: Expr<'a>,
    promise: Option<Promise<'a>>,
}

/// An `await` that has reached its label.
#[derive(Drop)]
struct Suspended<'a> {
    future: Future<'a>,
    name: &'a str,
    lifetimes: &'a [Atoms],
    waiting: Waiting<'a>,
    label: u32,
    at_label: State<'a>,
    described: Hole,
    /// The steps of its cancel branch.
    canceling: Hole,
}

/// An `await` whose cancel branch is being walked.
#[derive(Drop)]
pub(crate) struct Canceling<'a> {
    suspended: Suspended<'a>,
    rest: Holes,
    first_entry: u32,
}

/// A call of the awaited future's `poll` or `finish`.
#[derive(Drop)]
struct Method<'a> {
    called: Called<'a>,
    /// Its number in the table.
    callee: Expr<'a>,
    regions: Expr<'a>,
    parameters: Vec<Type<'a>>,
}

impl<'a> Builder<'a> {
    // Promises

    /// `future` is the result of a call at these arguments.
    pub(crate) fn note_promise(
        &mut self,
        clauses: Expr<'a>,
        lone: Option<Expr<'a>>,
        arguments: &[Typed<'a>],
        future: Typed<'a>,
        kept: Expr<'a>,
    ) {
        let x = self.exprs;
        let reached = x.field(x.field(kept, "promises"), "can_poll");
        self.promises.push(Promise {
            future: future.term,
            clauses: Typed::apply(x, clauses, arguments).term,
            lone: lone.map(|it| Typed::apply(x, it, arguments).term),
            kept,
            reached,
        });
    }

    fn promise_of(&self, future: Expr<'a>) -> Option<Promise<'a>> {
        self.promises.iter().find(|it| it.future == future).copied()
    }

    /// After a drop, which gave the fact `dropped`.
    pub(crate) fn learn_canceled(&mut self, value: Typed<'a>, dropped: Expr<'a>) {
        if let Some(it) = self.promise_of(value.term) {
            let (x, entry) = (self.exprs, self.begin_entry("canceled"));
            let proof = x.apply(
                x.field(x.field(it.kept, "cancels"), "canceled"),
                &[it.future, it.reached, dropped],
            );
            self.add_part(entry, "", x.field(it.clauses, "canceled"), proof);
        }
    }

    /// If it is a method of a promised future, this shows that it ends, and that what it does is allowed.
    pub(crate) fn promised_guarantees(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
    ) -> Option<(Expr<'a>, Expr<'a>)> {
        let is_hidden = self.plan.opaque_type_of(called.function.id()).is_some();
        if self.may_always_panic() || self.must_end() || !is_hidden {
            return None;
        }

        let (x, call, method) = (
            self.exprs,
            self.guaranteed_call().term,
            called.function.seen.item().name(),
        );
        let receiver = values.first()?.term;
        let it = self.promise_of(if method == "poll" {
            x.field(receiver, "old")
        } else {
            receiver
        })?;
        let (promises, cancels) = (x.field(it.kept, "promises"), x.field(it.kept, "cancels"));
        let keeps = match method {
            "poll" => x.apply(
                x.field(promises, "polls"),
                &[call, receiver, values.get(1)?.term, it.reached],
            ),
            "finish" => x.apply(x.field(promises, "finishes"), &[call, receiver]),
            "drop" => x.apply(
                x.field(cancels, "drops"),
                &[
                    call,
                    receiver,
                    self.import(&statements::logic("Pending"), &[]),
                    it.reached,
                ],
            ),
            _ => return None,
        };

        let mut ends = x.field(keeps, "0");
        let allowed = if self.bans_more() {
            let effects = self.clause(called.function, "allows", &called.arguments, values);
            self.ask_within_limit(name, effects)
        } else {
            let cause = self
                .clause(called.function, "panics_only_if", &called.arguments, values)
                .forward(x, x.the("cause"));
            let own = if method == "finish" {
                x.call("from_empty", &[x.apply(x.field(keeps, "1"), &[cause])])
            } else {
                let promised = x.call("panics_too", &[x.field(keeps, "1"), cause]);
                self.promised_panic(it, called, name, promised)
            };
            self.by_panics(x.function(&["cause"], own))
        };

        if !self.is_total() {
            return Some((x.call("from_never", &[x.the("total")]), allowed));
        }
        if method != "finish" {
            ends = x.apply(ends, &[self.promised_end(it, called, name)]);
        }
        Some((
            self.clause(called.function, "total_if", &called.arguments, values)
                .backward(x, ends),
            allowed,
        ))
    }

    fn promised_clause(&self, it: Promise<'a>, keyword: &str) -> Typed<'a> {
        let x = self.exprs;
        Typed::apply(x, x.field(it.clauses, keyword), &[self.guaranteed_call()])
    }

    fn promised_end(&mut self, it: Promise<'a>, called: &Called<'a>, name: &str) -> Expr<'a> {
        let promised = self.promised_clause(it, "total_if");
        match self.ends_by_default(called) {
            Some(proof) => promised.forward(self.exprs, proof),
            None => self.ask_if_total(&format!("{name}-ends"), Typed::fixed(promised.term)),
        }
    }

    fn promised_panic(
        &mut self,
        it: Promise<'a>,
        called: &Called<'a>,
        name: &str,
        cause: Expr<'a>,
    ) -> Expr<'a> {
        let promised = self.panics(self.promised_clause(it, "allows"));
        let decoded = promised.backward(self.exprs, cause);
        if let Some(proof) = self.panics_by_default(called, decoded) {
            return proof;
        }

        let passes_panic = self.ask_passes_panic(name, Typed::fixed(promised.term));
        self.exprs.apply(passes_panic, &[cause])
    }

    // Awaiting

    /// Gives what is left to do after the cancel branch, if that has to be walked.
    pub(crate) fn await_future(
        &mut self,
        it: Await<'a>,
        step: &'a Step<'a>,
    ) -> Result<Option<Canceling<'a>>, Unsupported> {
        let Rule::Await(lifetimes) = step.rule() else {
            return self.unsupported("this `await`");
        };
        let future = Future::of(it.saved.coroutine());
        let (x, name, kept) = (
            self.exprs,
            self.name_of(step)?,
            &self.function.variables(it.kept),
        );
        for binding in &self.state.variables.clone() {
            if !kept.contains(&binding.variable) {
                self.discard(binding.variable);
            } else {
                self.polling.sending.held.push(binding.ty.clone());
            }
        }
        self.empty_released();
        self.pin(it.future);
        self.set_account_aside();

        let (label, record, before) = (self.new_label(), self.record_now(), self.state.copy());
        let known = self.restate(&record);
        let waiting = self.waiting(it);
        let after_cut = self.begin_lemma(label, x.call("a_wait", &[known, self.waited(&waiting)]));

        let (described, later, canceling) = (x.hole(), x.hole(), x.hole());
        let after = self.declare(
            &format!("after-{}", label.number),
            Role::Abbreviation,
            x.library("Steps"),
            x.at(later),
        );
        x.fill(
            before.rest.steps,
            x.call(
                "in_task",
                &[x.call("await", &[x.at(described), x.at(canceling)]), after],
            ),
        );
        x.fill(before.rest.lemmas, after_cut.lemma);
        x.fill(
            self.state.rest.steps,
            x.call(
                "in_task",
                &[x.call("keep_polling", &[x.at(described)]), after],
            ),
        );
        self.state.rest.steps = later;

        let at_label = self.resume(before);
        let witness = self.witness(&record);
        let arrived = self.arrival(&at_label, witness);
        self.conclude(arrived);

        self.resume(at_label.copy());
        self.begin_cancel_at(Suspended {
            future,
            name,
            lifetimes,
            waiting,
            label: label.number,
            at_label,
            described,
            canceling,
        })
    }

    fn poll_until_ready(&mut self, suspended: Suspended<'a>) -> Result<(), Unsupported> {
        let Suspended {
            future,
            name,
            lifetimes,
            waiting,
            label,
            at_label,
            described,
            ..
        } = suspended;
        let (x, it) = (self.exprs, waiting.it);

        self.resume(at_label);
        self.take_up_account();
        let output = self.assigned_type(it.destination, &self.regions(lifetimes));
        let (callee, regions) = self.keep_polling(&waiting, name)?;
        x.fill(
            described,
            x.value(&[
                ("state", x.number(it.state)),
                ("label", x.number(label)),
                ("kept", self.kept_locals(it.saved)),
                ("future", self.local(it.future)),
                ("callee", callee),
                ("regions", regions),
                ("polled", self.local(it.polled)),
                ("destination", self.local(it.destination)),
                ("output", self.kind(&output)),
            ]),
        );
        self.once_ready(&waiting, &output, name)?;
        if self.has_rest() {
            self.start_rest();
        }
        Ok(())
    }

    fn waiting(&mut self, it: Await<'a>) -> Waiting<'a> {
        let (future, poll) = (self.binding(it.future), self.variable_type(it.polled, &[]));
        self.note_opened(&poll);

        let (x, witness) = (self.exprs, self.plain_type(it.witness));
        let reaches = x.field(self.goal_members(&witness), "reaches");
        let (pending, ready) = (
            self.constructor(&poll, PENDING),
            self.constructor(&poll, READY),
        );
        Waiting {
            it,
            ty: future.ty,
            poll,
            first: future.value,
            was_polled: x.call("WasPolled", &[reaches, pending]),
            was_awaited: x.call("WasAwaited", &[reaches, pending, ready]),
            promise: self.promise_of(future.value.typed.term),
        }
    }

    /// The cut's `Waited`.
    fn waited(&self, waiting: &Waiting<'a>) -> Expr<'a> {
        let x = self.exprs;
        let values = [
            self.decode(&waiting.ty, x.the("first")),
            self.decode(&waiting.ty, x.the("now")),
            self.decode(&waiting.poll, x.the("result")),
        ];
        x.function(
            &["ends", "first", "now", "result"],
            x.apply(waiting.was_awaited, &values),
        )
    }

    /// Gives goals the value that the future is pending at.
    fn note_pending(
        &mut self,
        waiting: &Waiting<'a>,
        name: &str,
        model: Expr<'a>,
        waited: Expr<'a>,
    ) -> Value<'a> {
        let (x, entry) = (self.exprs, self.begin_entry(name));
        let now = self.add_unknown(entry, "future", &waiting.ty, model);

        let claim = Typed::apply(
            x,
            waiting.was_polled,
            &[
                waiting.first.typed,
                now.typed,
                Typed::fixed(self.constructor(&waiting.poll, PENDING)),
            ],
        );
        let polled = self.add_fact(entry, "polled", claim, x.field(waited, "0"));
        if let Some(it) = waiting.promise {
            self.promises.push(Promise {
                future: now.typed.term,
                clauses: it.clauses,
                lone: it.lone,
                kept: it.kept,
                reached: x.apply(polled, &[it.future, it.reached]),
            });
        }
        now
    }

    /// Shows that each poll may be made. Gives its callee and its lifetimes.
    fn keep_polling(
        &mut self,
        waiting: &Waiting<'a>,
        name: &str,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, one_poll) = (self.exprs, self.exprs.hole());
        let not_ready = x.call(
            "not_yet_ready",
            &[x.the("same"), self.logic_name("output_of"), x.refl()],
        );
        self.show(x.pair(
            x.function(&["start", "reached"], x.the("reached")),
            x.function(&["output", "same"], not_ready),
        ));
        self.show(x.at(one_poll));

        let afterwards = self.state.copy();
        self.state.rest.proof = one_poll;
        let (model, own_name, context, waited) = (
            self.assume("now"),
            self.assume("name"),
            self.assume("context"),
            self.assume("waited"),
        );
        let now = self.note_pending(waiting, name, model, waited);

        let Method {
            called,
            callee,
            regions,
            parameters,
        } = self.future_method(waiting, POLL)?;
        let [receiver_type, context_type] = parameters.as_slice() else {
            return self.unsupported("an `await`, with a core whose `poll` has other parameters");
        };
        let (entry, reference) = (
            self.begin_entry("poll"),
            x.call("mut_model", &[own_name, model]),
        );
        let last = self.add_unknown(entry, "new", &waiting.ty, x.apply(x.ends(), &[own_name]));
        let values = [
            mut_value(x, own_name, now, last.typed).typed,
            self.add_unknown(entry, "context", context_type, context)
                .typed,
        ];

        self.show_allowed(
            &called,
            name,
            &values,
            &[
                self.decode(receiver_type, reference),
                self.decode(context_type, context),
            ],
            x.unit(),
        );

        let ensured = x.lowered(x.the("ensured"));
        let before = x.apply(x.field(waited, "0"), &[x.the("start"), x.the("reached")]);
        let further = x.apply(x.field(ensured, "advances"), &[x.the("start"), before]);
        let both = x.pair(
            x.function(&["start", "reached"], further),
            x.field(ensured, "can_finish"),
        );
        self.conclude(x.function(&["result", "ensured"], both));
        self.resume(afterwards);
        Ok((callee, regions))
    }

    fn once_ready(
        &mut self,
        waiting: &Waiting<'a>,
        output: &Type<'a>,
        name: &str,
    ) -> Result<(), Unsupported> {
        let (x, it) = (self.exprs, waiting.it);
        let (model, returned, waited) = (
            self.assume("last"),
            self.assume("returned"),
            self.assume("waited"),
        );
        self.continue_turns(
            it,
            &waiting.ty,
            waiting.first,
            self.decode(output, returned),
        );
        let entry = self.begin_entry(name);
        let (result, last) = (
            self.add_unknown(entry, "result", output, returned),
            self.add_unknown(entry, "future", &waiting.ty, model),
        );

        let ready = Typed::apply(x, self.constructor(&waiting.poll, READY), &[result.typed]);
        let claim = Typed::apply(
            x,
            waiting.was_polled,
            &[waiting.first.typed, last.typed, ready],
        );
        let polled = self.add_fact(entry, "polled", claim, x.field(waited, "0"));
        if let Some(promise) = waiting.promise {
            let reached = x.apply(polled, &[promise.future, promise.reached]);
            let proof = x.apply(
                x.field(x.field(promise.kept, "promises"), "ensures"),
                &[last.typed.term, result.typed.term, reached],
            );
            let (claim, proof) = match promise.lone {
                Some(clause) => {
                    let claim = x.apply(clause, &[result.typed.term]);
                    let named = x.record(Braces::Telescope, &[(x.common(FIRST_ENSURES), claim)]);
                    (
                        x.record(Braces::Telescope, &[(x.common("lower"), named)]),
                        x.lifted(x.value(&[(FIRST_ENSURES, x.lowered(proof))])),
                    )
                }
                None => (
                    x.apply(x.field(promise.clauses, "ensures"), &[result.typed.term]),
                    proof,
                ),
            };
            self.add_part(entry, "ensures", claim, proof);
            self.promises.push(Promise {
                future: last.typed.term,
                clauses: promise.clauses,
                lone: promise.lone,
                kept: promise.kept,
                reached,
            });
        }
        self.define(it.destination, output, result);
        self.note_facts(entry, "range", it.destination, output, result);

        let Method {
            called,
            callee,
            regions,
            ..
        } = self.future_method(waiting, FINISH)?;
        let call = x.call(
            "drop_call",
            &[
                self.local(it.future),
                x.number(self.scratch(UNIT)),
                callee,
                regions,
            ],
        );
        self.step("with_pin", &[x.call("finish_pinned", &[call])]);

        let given = self.decode(output, returned);
        let reached = x.apply(x.field(waited, "1"), &[given, x.refl()]);
        let required = x.value(&[
            ("0", x.field(reached, "0")),
            ("1", given),
            ("2", x.field(reached, "1")),
        ]);
        let required = x.lifted(required);
        self.show_allowed(
            &called,
            &format!("{name}-finish"),
            &[last.typed],
            &[self.decode(&waiting.ty, model)],
            required,
        );

        let (_, ensured) = (self.assume("returned"), self.assume("ensured"));
        if waiting.promise.is_none() {
            let entry = self.begin_entry(&format!("{name}-finished"));
            self.add_fact(
                entry,
                "",
                self.clause(
                    called.function,
                    "ensures",
                    &called.arguments,
                    &[last.typed, Typed::fixed(x.unit())],
                ),
                ensured,
            );
        }

        let place = self.function.places().of(it.future);
        self.set_value(place, last);
        self.note_unpinned(place);
        self.note_moved(place);
        Ok(())
    }

    fn future_method(
        &mut self,
        waiting: &Waiting<'a>,
        index: u32,
    ) -> Result<Method<'a>, Unsupported> {
        let (x, Some(method)) = (self.exprs, self.lang_method(LangItem::Future, index)) else {
            return self.unsupported("an `await`, with a core that has no `Future`");
        };
        let (own, of_future) = (method.1.lifetime_count(), self.lifetimes_in(&waiting.ty));

        // The step picks the method's own lifetimes, so each differs from all others.
        let (mut given, mut regions) = (Vec::new(), vec![x.list(&[]); own]);
        for _ in 0..own {
            given.push(x.at(x.hole()));
        }
        given.extend_from_slice(&of_future);
        regions.extend_from_slice(&of_future);
        self.calling.described = crate::callees::relaxed::CallLifetimes::new(&given);

        let (called, number, parameters) = self.method_row(
            waiting.it.witness,
            method,
            &mut regions,
        )?;
        Ok(Method {
            called,
            callee: x.number(number),
            regions: x.list(&regions),
            parameters,
        })
    }

    // Canceling

    fn begin_cancel_at(
        &mut self,
        suspended: Suspended<'a>,
    ) -> Result<Option<Canceling<'a>>, Unsupported> {
        let (x, rest, first_entry) = (
            self.exprs,
            Holes::new(self.exprs),
            self.asked.parts.entry_count(),
        );
        let Some(drop) = suspended.future.items.drop else {
            x.fill(suspended.canceling, x.library("unreachable"));
            self.poll_until_ready(suspended)?;
            return Ok(None);
        };

        self.switch_to_cancel(drop, &suspended.waiting, suspended.name, rest)?;
        Ok(Some(Canceling {
            suspended,
            rest,
            first_entry,
        }))
    }

    fn switch_to_cancel(
        &mut self,
        drop: FunctionRef<'a>,
        waiting: &Waiting<'a>,
        name: &str,
        rest: Holes,
    ) -> Result<(), Unsupported> {
        let x = self.exprs;
        self.switch_to(drop)?;
        self.state.rest = rest;
        self.state.measures.clear();
        let now = self.note_pending(waiting, name, x.the("now"), x.the("waited"));
        self.set_value(self.function.places().of(waiting.it.future), now);
        self.take_mark(true)
    }

    pub(crate) fn end_cancel_at(&mut self, canceling: Canceling<'a>) -> Result<(), Unsupported> {
        let Canceling {
            suspended,
            rest,
            first_entry,
        } = canceling;
        let Suspended {
            future,
            name,
            waiting,
            label,
            ..
        } = &suspended;
        let x = self.exprs;
        self.end_cancel(
            &self.function.variables(waiting.it.kept),
            &format!("{name}-canceled"),
        );

        let (steps, needs) = (
            self.declare(
                &format!("cancel-{label}"),
                Role::Abbreviation,
                x.library("Steps"),
                x.at(rest.steps),
            ),
            x.common("needs"),
        );
        let ty = x.call(
            "CancelGoals",
            &[
                self.cite_inner("claims"),
                self.cite_inner("cuts"),
                x.at(suspended.described),
                steps,
            ],
        );
        let proof = x.function(
            &["sizes", "ends", "models", "now", "known", "waited"],
            x.add(Node::LemmaProof(first_entry, x.at(rest.proof))),
        );
        let lemma = self.declare_inner(
            &format!("from-{label}"),
            Role::Lemma,
            x.pi(needs, self.needs_type(), ty),
            x.lambda(needs, x.pair(proof, x.at(rest.lemmas))),
        );

        self.polling.cancels.push(x.apply(lemma, &[x.bound(needs)]));
        self.switch_to(future.items.poll.declared)?;
        x.fill(suspended.canceling, steps);
        self.poll_until_ready(suspended)
    }

    /// What runs if the future is dropped before its first poll.
    pub(crate) fn cancel_unstarted(&mut self) -> Result<(), Unsupported> {
        self.take_mark(true)?;
        self.body(self.function.on_cancel())?;
        self.close_body()?;
        self.end_cancel(&[], "canceled");
        Ok(())
    }

    fn end_cancel(&mut self, kept: &[Variable<'a>], goal: &str) {
        if self.walk.is_reachable {
            self.vacate(kept);
            let answer = self.ask_async("canceled", goal, &[]);
            self.last_step("return_canceled", &[self.cite("tables")]);
            self.conclude(answer);
        }
    }
}

/// A proof of `poll`'s `ensures`, for a future that keeps the default `suspends`. `reached` gives some
/// start that reaches the new value.
pub(crate) fn polled<'a>(x: &'a Exprs, advances: Expr<'a>, reached: Expr<'a>) -> Expr<'a> {
    x.value(&[
        ("advances", advances),
        ("can_finish", x.constantly(x.constantly(reached))),
        ("waits", x.constantly(x.constantly(x.refl()))),
    ])
}
