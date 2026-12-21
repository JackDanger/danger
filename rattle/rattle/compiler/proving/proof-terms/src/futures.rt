// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn` has one derivation, which proves four functions and defines the type that they hide.

pub(crate) mod awaits;
mod certificates;
mod defaults;
mod frames;
mod hidden;
mod late;
mod recursion;
mod rest;
mod saved;
mod sending;
pub(crate) mod turns;

use crate::builder::{Builder, Holes};
use crate::certificate::tables::CalleeRow;
use crate::handles::{Coroutine, Operand};
use crate::items::{Callable, Mentioned, UNSTATED};
use crate::ownership::values::{Typed, listed_at};
use crate::terms::expr::{Braces, Expr, plus};
use crate::terms::refusals::Flaw;
use crate::{Blame, Role, Unsupported};
use base::ItemId;
use levels::Solution;
use statements::{Region, Selection, Slot, Sort};
use types::{DataRef, FunctionRef, TraitImplRef};

#[derive(Clone, Copy)]
pub(crate) struct Future<'a> {
    pub(crate) coroutine: Coroutine<'a>,
    pub(crate) items: &'a Items<'a>,
}

impl<'a> Future<'a> {
    fn of(coroutine: Coroutine<'a>) -> Self {
        Future {
            coroutine,
            items: coroutine.items(),
        }
    }
}

/// What is kept between the functions of one `async fn`.
#[derive(Drop)]
pub(crate) struct Polling<'a> {
    /// The names of `poll`'s, each with the one that contracts have for it.
    generics: Vec<(String, Option<String>)>,
    /// `drop`'s callees while the builder is in `poll`, and the reverse.
    other_callees: Vec<CalleeRow<'a>>,
    /// The lemma for each `await`'s cancel branch.
    pub(crate) cancels: Vec<Expr<'a>>,
    /// If the function calls itself.
    outline: Option<recursion::Outline<'a>>,
    sending: sending::Sending<'a>,
}

impl<'a> Polling<'a> {
    pub(crate) fn new() -> Self {
        Polling {
            generics: Vec::new(),
            other_callees: Vec::new(),
            cancels: Vec::new(),
            outline: None,
            sending: sending::Sending::default(),
        }
    }
}

/// An `async fn`, its future's type, and that one's methods.
#[derive(Clone, Copy)]
pub(crate) struct Ids {
    pub(crate) function: ItemId,
    pub(crate) ty: ItemId,
    pub(crate) poll: ItemId,
    pub(crate) finish: ItemId,
    pub(crate) drop: ItemId,
}

impl Ids {
    pub(crate) fn of(function: ItemId) -> Self {
        let ty = function.child("future");
        let (future, drop) = (ty.child("impl-Future"), ty.child("impl-Drop"));
        Ids {
            function,
            ty,
            poll: future.child("poll"),
            finish: future.child("finish"),
            drop: drop.child("drop"),
        }
    }
}

/// The same, once they are found. A linear future has no `drop`.
#[derive(Clone, Copy)]
pub(crate) struct Items<'a> {
    pub(crate) function: Callable<'a>,
    pub(crate) ty: DataRef<'a>,
    pub(crate) poll: Callable<'a>,
    finish: Callable<'a>,
    pub(crate) drop: Option<FunctionRef<'a>>,
}

impl<'a> Items<'a> {
    pub(crate) fn of(
        levels: &'a Solution,
        mentioned: &Mentioned<'a>,
        function: FunctionRef<'a>,
    ) -> Result<Items<'a>, (&'static str, Blame)> {
        let unstated = (UNSTATED, Blame::Program);
        let future = function.future().ok_or(missing())?;
        Ok(Items {
            function: mentioned
                .callable(function)
                .ok_or(unstated)?
                .at_own_levels(levels),
            ty: future.ty,
            poll: mentioned
                .callable(method_in(future.polls, "poll")?)
                .ok_or(unstated)?
                .at_own_levels(levels),
            finish: mentioned
                .callable(method_in(future.polls, "finish")?)
                .ok_or(unstated)?
                .at_own_levels(levels),
            drop: match future.drops {
                Some(drops) => Some(method_in(drops, "drop")?),
                None => None,
            },
        })
    }
}

/// The impl has the methods that its trait declares.
fn method_in<'a>(
    owner: TraitImplRef<'a>,
    name: &str,
) -> Result<FunctionRef<'a>, (&'static str, Blame)> {
    for method in owner.implementation.methods() {
        if method.item().name() == name {
            return Ok(method);
        }
    }
    Err((
        "an `async fn`, where `core` lacks a method of `Future` or `Drop`",
        Blame::Program,
    ))
}

pub(crate) fn missing() -> (&'static str, Blame) {
    (Flaw::NoItem.message(), Blame::Compiler)
}

impl<'a> Builder<'a> {
    pub(crate) fn is_async(&self) -> bool {
        self.future.is_some()
    }

    /// Of an `async fn`'s four functions, only `poll` has.
    pub(crate) fn has_the_body(&self) -> bool {
        match self.future {
            Some(future) => self.own.id() == future.items.poll.id(),
            None => true,
        }
    }

    /// The function whose clauses the author wrote.
    pub(crate) fn written_function(&self) -> Callable<'a> {
        match self.future {
            Some(future) => future.items.function,
            None => self.own,
        }
    }

    /// From `poll` to `drop`, or back.
    pub(crate) fn switch_to(&mut self, method: FunctionRef<'a>) -> Result<(), Unsupported> {
        std::mem::swap(&mut self.tables.callees, &mut self.polling.other_callees);
        if self.takes_locks() {
            self.state.this_poll = None;
        }
        self.enter_scope(self.callable(method)?.at_own_levels(self.function.levels()))
    }

    pub(crate) fn prove_future(&mut self, coroutine: Coroutine<'a>) -> Result<(), Unsupported> {
        let (x, items, at_first) = (self.exprs, coroutine.items(), self.state.copy());
        self.future = Some(Future::of(coroutine));
        self.is_early = vec![false; self.is_early.len()];
        self.enter_scope(items.poll)?;
        for slot in self.own_scope.scope.slots() {
            if Selection::All.has(slot.sort) {
                let stated = self.stated_as(slot);
                self.polling.generics.push((slot.name.clone(), stated));
            }
        }
        if self.uses_own_future(items) {
            self.make_outline(items)?;
        }

        let mut unstarted = None;
        if let Some(drop) = items.drop {
            self.switch_to(drop)?;
            self.state.rest = Holes::new(x);
            unstarted = Some(self.enter_function()?);
            self.cancel_unstarted()?;

            self.switch_to(items.poll.declared)?;
            self.resume(at_first);
        }

        let start = self.enter_function()?;
        self.body(self.function.body())?;
        self.declare_goals();

        let type_laws = self.declare_function(coroutine, items, start, unstarted)?;
        self.declare_hidden(items);
        self.prove_poll(items.ty, start, type_laws)?;
        let limits_panics = self.excuses_late_polls();
        if let (Some(rest), Some(drop)) = (unstarted, items.drop) {
            self.switch_to(drop)?;
            self.prove_drop(rest, type_laws)?;
        }
        self.enter_scope(items.finish)?;
        self.prove_finish();
        self.enter_scope(items.function)?;
        let sends = self.keeps_to_rule(items.ty)?;
        self.prove_create(coroutine, items.drop.is_none(), limits_panics, sends);
        Ok(())
    }

    // Its own clauses

    fn async_clauses(&self, arguments: &[Typed<'a>]) -> Typed<'a> {
        let own = self.itself();
        Typed::apply(
            self.exprs,
            self.cite_at(self.written_function(), "clauses", &own.arguments),
            arguments,
        )
    }

    pub(crate) fn async_clause(&self, keyword: &str, values: &[Typed<'a>]) -> Typed<'a> {
        let (x, mut arguments) = (self.exprs, Vec::new());
        for it in &self.state.parameters {
            arguments.push(it.original.typed);
        }

        let mut clause = self.async_clauses(&arguments).field(x, keyword);
        for value in values {
            clause = Typed {
                term: x.apply(clause.term, &[value.term]),
                path: x.apply(clause.path, &[value.path]),
            };
        }
        clause
    }

    /// Comes before a goal about `total_if` or `allows`, which are about one poll or the drop.
    pub(crate) fn note_this_poll(&mut self) {
        if self.may_always_panic() && !self.holds_a_lock() {
            self.state.this_poll = None;
        } else {
            self.name_this_poll();
        }
    }

    pub(crate) fn name_this_poll(&mut self) {
        if self.is_async() {
            let (x, entry) = (self.exprs, self.begin_entry("this-poll"));
            let call = self.add_part(entry, "", x.library("ThisCall"), self.decoded_poll());
            self.state.this_poll = Some(Typed::fixed(call));
        }
    }

    pub(crate) fn decoded_poll(&self) -> Expr<'a> {
        let x = self.exprs;
        x.call("own_call", &[x.the("entry"), x.ends()])
    }

    /// The one that a method's `requires` and `ensures` get.
    pub(crate) fn call_seen_by(&mut self, method: Callable<'a>) -> Typed<'a> {
        let summary = method.summary();
        if reads_poll(summary, "requires") || reads_poll(summary, "ensures") {
            self.name_this_poll();
            return self.guaranteed_call();
        }
        self.state.this_call.typed
    }

    /// The `ThisCall` that those two clauses get.
    pub(crate) fn guaranteed_call(&self) -> Typed<'a> {
        self.state.this_poll.unwrap_or(self.state.this_call.typed)
    }

    /// The same, as the checker has it in the function's own clauses.
    pub(crate) fn own_decoded_call(&self) -> Expr<'a> {
        match self.state.this_poll {
            Some(poll) => poll.term,
            None => self.state.this_call.decoded,
        }
    }

    pub(crate) fn ask_async(
        &mut self,
        keyword: &str,
        goal: &str,
        values: &[Typed<'a>],
    ) -> Expr<'a> {
        let (summary, claim) = (self.own.summary(), self.async_clause(keyword, values));
        let is_written = if keyword == "canceled" {
            summary.has_canceled
        } else {
            summary.has_promise
        };
        if is_written {
            self.ask(goal, claim)
        } else {
            self.exprs.unit()
        }
    }

    pub(crate) fn return_ready(
        &mut self,
        operand: Operand<'a>,
        goal: &str,
    ) -> Result<(), Unsupported> {
        let (argument, value) = self.argument(operand)?;
        self.vacate_since(None);

        let answer = self.ask_async("ensures", goal, &[value.typed]);
        self.set_account_aside();
        self.last_step("return_ready", &[self.cite("tables"), argument]);
        self.conclude(answer);
        Ok(())
    }

    // Generics. Those of `poll` stand for each function's.

    pub(crate) fn future_generics(&self, items: &Items<'a>) -> Expr<'a> {
        self.cite_function(items.poll, "Generics")
    }

    /// The slot that contracts have for this one. A block's have an earlier lifetime for one that has to be the
    /// same, and none for one that has to be `'static`.
    fn stated_as(&self, slot: &Slot) -> Option<String> {
        let (Sort::Lifetime, [index]) = (slot.sort, slot.path.as_slice()) else {
            return Some(slot.name.clone());
        };
        match self.own_scope.scope.own().regions.get(*index as usize)? {
            Region::Slot(stated) => Some(self.own_slots().get(*stated)?.name.clone()),
            _ => None,
        }
    }

    /// Gives a term the generics and the arguments that this function's entry has.
    pub(crate) fn in_entry(&self, body: Expr<'a>) -> Expr<'a> {
        if self.has_paired_generics() {
            return self.exprs.given(
                "generics",
                self.exprs
                    .field(self.exprs.field(self.exprs.the("entry"), "generics"), "0"),
                self.with_written_ghosts(body),
            );
        }
        let Some(Future { items, .. }) = self.future else {
            return body;
        };

        let (x, entry, own) = (self.exprs, self.exprs.the("entry"), self.own_slots());
        let (mut given, mut late_count) = (Vec::new(), 0u32);
        for (name, _) in &self.polling.generics {
            let is_late = !own.iter().any(|slot| slot.name == *name);
            given.push((
                name,
                if is_late {
                    x.call("region_at", &[entry, x.number(late_count)])
                } else {
                    x.field(x.field(entry, "generics"), name)
                },
            ));
            late_count = plus(late_count, is_late as u32);
        }
        let mut fields = Vec::new();
        for (name, stated) in &self.polling.generics {
            let found = given.iter().find(|it| stated.as_ref() == Some(it.0));
            fields.push((x.common(name), found.map_or(x.list(&[]), |it| it.1)));
        }

        let receiver = listed_at(x, x.field(x.field(entry, "arguments"), "models"), 0);
        let future = if self.own.id() == items.poll.id() {
            x.call("mut_now", &[receiver])
        } else {
            receiver
        };
        x.given(
            "generics",
            x.record(Braces::Value, &fields),
            x.given("arguments", x.call("right_of", &[future]), body),
        )
    }

    /// A part of the future's type, so it can't mention an entry.
    pub(crate) fn declare_carried(
        &mut self,
        items: &Items<'a>,
        suffix: &str,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let ty = x.pi(
            x.common("declarations"),
            x.library("Declarations"),
            x.pi(x.common("generics"), self.future_generics(items), ty),
        );
        self.declare(
            suffix,
            Role::Abbreviation,
            ty,
            x.function(&["declarations", "generics"], body),
        );
        self.cite_carried(suffix)
    }

    /// Its `AsyncFunction`, as the current certificate has it.
    fn own_future(&self) -> Expr<'a> {
        self.as_tracked(self.cite_carried("function"))
    }

    fn cite_carried(&self, suffix: &str) -> Expr<'a> {
        let x = self.exprs;
        x.apply(
            self.cite(suffix),
            &[x.the("declarations"), x.the("generics")],
        )
    }
}

/// Whether that clause may read what differs between polls, which is all of `this-call` but `ends`.
pub(crate) fn reads_poll(summary: &statements::Summary, keyword: &str) -> bool {
    summary.wordings.iter().any(|it| it.part.as_str() == keyword
        && it
            .text
            .as_str()
            .replace("this-call.ends", "")
            .contains("this-call"))
}
