// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Collects a closure's goals and returns during its walk, and proves it from them.

use super::Contract;
use super::restating::{Restated, Restating};
use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::known::Entry;
use crate::handles::Point;
use crate::terms::expr::{Binder, Braces, Expr, Hole, Node};
use crate::terms::text::known::Printed;
use antt::Term;
use base::ItemId;
use goals::Library;
use limits::MAX_STRINGS_IN_POST;
use statements::Inferred;

#[derive(Drop)]
pub(crate) struct Reading<'a> {
    inferred: Inferred,
    restating: Restating<'a>,
    /// The same, but it also writes out each string. A goal that knows of one stays in the closure.
    in_post: Restating<'a>,
    /// The generic arguments, the closure and its arguments.
    binders: Vec<Binder<'a>>,
    result: Binder<'a>,
    /// Only an `FnMut` has it.
    after: Option<After<'a>>,
    goals: Vec<(Binder<'a>, Expr<'a>)>,
    returns: Vec<Return<'a>>,
    shown: Vec<Shown<'a>>,
}

/// The closure after the call. Its `post` takes that, and each goal is for any.
#[derive(Clone, Copy)]
struct After<'a> {
    entry: Entry<'a>,
    ty: Expr<'a>,
    value: Expr<'a>,
}

#[derive(Clone, Copy)]
struct Return<'a> {
    ty: Expr<'a>,
    value: Expr<'a>,
    /// For the value as a case of the sum, which isn't known until the walk ends.
    case: Hole,
}

/// A goal's claim or a returned value, for the contract's text.
#[derive(Drop)]
struct Shown<'a> {
    known: Vec<Entry<'a>>,
    label: String,
    point: Point<'a>,
    term: Expr<'a>,
    advice: String,
    /// What the contract leaves out.
    lost: Vec<Expr<'a>>,
}

impl<'a> Builder<'a> {
    /// A closure that releases a lock, or has a part that is proved by hand, requires and ensures nothing.
    pub(crate) fn start_reading(&self) -> Option<Box<Reading<'a>>> {
        let inferred = statements::inferred_of(self.plan.summaries(), self.own.item())?;
        if self.takes_locks()
            || self.has_starred_calls()
            || self.resources.hands.has_any()
            || self.uses_other_opaque_types()
        {
            return None;
        }

        let (x, mut restating) = (self.exprs, self.new_restating());
        let mut binders = self.rename_generics(&mut restating);
        let (closure, arguments) = (x.fresh("self"), x.fresh("arguments"));
        binders.extend_from_slice(&[closure, arguments]);
        let after = self.rename_values(x.bound(closure), x.bound(arguments), &mut restating)?;
        Some(Box::new(Reading {
            inferred,
            in_post: restating.clone(),
            restating,
            binders,
            result: x.fresh("result"),
            after,
            goals: Vec::new(),
            returns: Vec::new(),
            shown: Vec::new(),
        }))
    }

    /// A closure's definitions are only for the opaque types in its header.
    fn uses_other_opaque_types(&self) -> bool {
        let own = statements::opaque_types_in(self.own.item());
        for used in &self.plan.opaque_below(self.own.id()) {
            let id = used.id();
            if !own.iter().any(|it| it.id() == id) {
                return true;
            }
        }
        false
    }

    fn new_restating(&self) -> Restating<'a> {
        let mut unbound = vec![self.exprs.common("generics")];
        for choice in &self.asked.choices {
            unbound.push(choice.binder);
        }
        Restating {
            exprs: self.exprs,
            renamed: Vec::new(),
            unbound,
            later: later_libraries(self.plan.krate()),
        }
    }

    /// Gives a variable for each generic argument that a clause takes.
    fn rename_generics(&self, restating: &mut Restating<'a>) -> Vec<Binder<'a>> {
        let (x, mut binders, mut renamed) = (self.exprs, Vec::new(), Vec::new());
        let mut cited = self.cite_at(self.own, "post", &self.itself().arguments);
        while let Node::Apply(function, argument) = x.node(cited) {
            let binder = x.fresh("generic");
            binders.push(binder);
            if restating.term(argument, &[]).is_none() {
                renamed.push((argument, x.bound(binder)));
            }
            cited = function;
        }
        restating.renamed = renamed;
        binders.reverse();
        binders
    }

    fn rename_values(
        &self,
        closure: Expr<'a>,
        arguments: Expr<'a>,
        restating: &mut Restating<'a>,
    ) -> Option<Option<After<'a>>> {
        let (x, [receiver, tuple]) = (self.exprs, self.state.parameters.as_slice()) else {
            return None;
        };
        let (own, name) = (receiver.original.typed.term, self.own.item().name());
        let ty = restating.term(receiver.original.ty, &[])?;
        restating
            .renamed
            .push((tuple.original.typed.term, arguments));

        let (mut fields, mut after) = (vec![("now", closure)], None);
        if name == "call_once" {
            restating.renamed.push((own, closure));
            return Some(None);
        } else if name == "call_mut" {
            let Node::Apply(_, pointee) = x.node(ty) else {
                return None;
            };
            let entry = Entry {
                number: u32::MAX,
                binder: x.fresh("self-after"),
            };
            fields = vec![("old", closure), ("new", x.known(entry, None))];
            after = Some(After {
                entry,
                ty: pointee,
                value: x.field(own, "new"),
            });
        }

        for &(field, value) in &fields {
            restating.renamed.push((x.field(own, field), value));
        }
        let whole = x.call("as_typed", &[ty, x.value(&fields)]);
        restating.renamed.push((own, whole));
        Some(after)
    }

    /// Makes a goal a field of the closure's `pre`, if that can state it with all that it knows. Gives its proof.
    pub(crate) fn require_of_caller(&mut self, name: &str, claim: Expr<'a>) -> Option<Expr<'a>> {
        let (ty, known) = self.restate_goal(claim)?;
        let pre = self.known_proof(self.own_clause("requires", None).term)?;
        let (x, unique) = (self.exprs, self.unused_goal_name(name));
        let shown = self.shown(
            format!("requires {unique}"),
            x.as_written(claim),
            Vec::new(),
        );

        let reading = self.asked.reading.as_mut()?;
        reading.goals.push((x.fresh(&unique), ty));
        reading.shown.push(shown);
        let field = x.field(x.lowered(pre), &unique);
        Some(x.convert(claim, x.apply(field, &[known]), true))
    }

    /// The field's type, and what it is applied to here.
    fn restate_goal(&self, claim: Expr<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, reading) = (self.exprs, self.asked.reading.as_ref()?);
        if reading.inferred != Inferred::PreAndPost || self.plain_proof(claim).is_some() {
            return None;
        }

        let mut known = Restated::new();
        if let Some(after) = reading.after {
            known.push(after.entry.binder, after.ty, after.value);
        }
        self.restate_entries(&reading.restating, true, &mut known);
        if !known.left_out.is_empty() {
            return None;
        }
        let claim = reading.restating.term(x.as_written(claim), &[])?;
        Some((x.pi(x.common("before"), known.ty(x), claim), known.value(x)))
    }

    /// A contract can't cite a static, so the `post` has this value for it.
    pub(crate) fn write_in_post(&mut self, cited: Expr<'a>, value: Expr<'a>) {
        if let Some(reading) = &mut self.asked.reading
            && reading.in_post.renamed.len()
                < reading
                    .restating
                    .renamed
                    .len()
                    .saturating_add(MAX_STRINGS_IN_POST)
        {
            reading.in_post.renamed.push((cited, value));
        }
    }

    /// Makes a return a case of the closure's `post`, with as much of what it knows as that can state. Gives a
    /// proof of the `post`.
    pub(crate) fn ensure_by_return(&mut self, returned: Expr<'a>) -> Option<Expr<'a>> {
        self.asked.reading.as_ref()?;
        let result = self.plain_type(self.function.result());
        let known = self.restate_return(self.value_type(&result), returned)?;
        let case = Return {
            ty: known.ty(self.exprs),
            value: known.value(self.exprs),
            case: self.exprs.hole(),
        };
        let shown = self.shown(String::from("returns"), returned, known.lost.clone());

        let reading = self.asked.reading.as_mut()?;
        reading.returns.push(case);
        reading.shown.push(shown);
        Some(self.exprs.lifted(self.exprs.at(case.case)))
    }

    fn restate_return(&self, ty: Expr<'a>, returned: Expr<'a>) -> Option<Restated<'a>> {
        let (x, reading, mut known) = (self.exprs, self.asked.reading.as_ref()?, Restated::new());
        self.restate_entries(&reading.in_post, false, &mut known);

        let is = x.call("Equal", &[ty, x.bound(reading.result), returned]);
        let field = x.fresh("self-returns");
        match reading.in_post.term(is, &known.left_out) {
            Some(is) => known.push(field, is, x.refl()),
            None => known.lost.push(x.bound(field)),
        }
        Some(known)
    }

    /// A `post` leaves out the arguments' ranges, which its caller knows.
    fn restate_entries(
        &self,
        restating: &Restating<'a>,
        has_ranges: bool,
        known: &mut Restated<'a>,
    ) {
        let x = self.exprs;
        for entry in self.state.entries() {
            let name = entry.binder.name;
            let is_taken = name == x.word("args") || name == x.word("requires");
            if !is_taken && (has_ranges || name != x.word("ranges")) {
                restating.add_entry(&self.asked.parts, entry, known);
            }
        }
    }

    fn shown(&self, label: String, term: Expr<'a>, lost: Vec<Expr<'a>>) -> Shown<'a> {
        Shown {
            known: self.state.entries(),
            label,
            point: self.walk.point,
            term,
            advice: self.asked.advice.clone(),
            lost,
        }
    }

    /// The types that its contract is made of.
    pub(crate) fn types_read(&self) -> Vec<Expr<'a>> {
        let mut all = Vec::new();
        if let Some(reading) = &self.asked.reading {
            all.extend(reading.goals.iter().map(|it| it.1));
            all.extend(reading.returns.iter().map(|it| it.ty));
        }
        all
    }

    pub(crate) fn infers_pre(&self) -> bool {
        matches!(&self.asked.reading, Some(it) if it.inferred == Inferred::PreAndPost)
    }

    pub(crate) fn requires_of_caller(&self, name: &str) -> bool {
        let word = self.exprs.word(name);
        matches!(&self.asked.reading, Some(it) if it.goals.iter().any(|goal| goal.0.name == word))
    }

    /// Completes the proofs of the returns. Gives the contract, and its definitions by their parts' names.
    pub(crate) fn finish_reading(
        &self,
    ) -> Result<Option<(Contract, Vec<(String, Term)>)>, Unsupported> {
        let Some(reading) = &self.asked.reading else {
            return Ok(None);
        };
        let mut bodies = self.definitions_of_pre(reading);
        if let Some(post) = self.sum_of_returns(reading) {
            bodies.push((String::from("post"), post));
        }

        let (x, mut definitions) = (self.exprs, Vec::new());
        for (part, mut body) in bodies {
            for binder in reading.binders.iter().rev() {
                body = x.lambda(*binder, body);
            }
            definitions.push((part, self.export(body)?));
        }

        let mut contract = Contract::new();
        for goal in &reading.goals {
            contract.goals.push(x.text(goal.0.name));
        }
        contract.text = self.contract_text(reading)?;
        Ok(Some((contract, definitions)))
    }

    fn definitions_of_pre(&self, reading: &Reading<'a>) -> Vec<(String, Expr<'a>)> {
        let (x, mut all, mut fields) = (self.exprs, Vec::new(), Vec::new());
        for &(name, ty) in &reading.goals {
            let part = format!("pre-{}", x.text(name.name));
            let mut field = self.cite_function(self.own, &part);
            for binder in &reading.binders {
                field = x.apply(field, &[x.bound(*binder)]);
            }
            fields.push((name, field));
            all.push((part, ty));
        }

        if !fields.is_empty() {
            let whole = x.record(Braces::Product, &fields);
            all.push((String::from("pre"), self.at_logic_level(whole)));
        }
        all
    }

    /// As a function of the result, and of the closure after the call.
    fn sum_of_returns(&self, reading: &Reading<'a>) -> Option<Expr<'a>> {
        let (x, (last, earlier)) = (self.exprs, reading.returns.split_last()?);
        let mut sum = last.ty;
        for it in earlier.iter().rev() {
            sum = x.call("Either", &[it.ty, sum]);
        }
        for (position, it) in earlier.iter().enumerate() {
            self.fill_case(it.case, position, x.call("inl", &[it.value]));
        }
        self.fill_case(last.case, earlier.len(), last.value);

        let mut post = self.at_logic_level(sum);
        if let Some(after) = reading.after {
            post = x.lambda(after.entry.binder, post);
        }
        Some(x.lambda(reading.result, post))
    }

    fn fill_case(&self, hole: Hole, position: usize, mut value: Expr<'a>) {
        for _ in 0..position {
            value = self.exprs.call("inr", &[value]);
        }
        self.exprs.fill(hole, value);
    }

    pub(super) fn at_logic_level(&self, claim: Expr<'a>) -> Expr<'a> {
        let raised = self.import(&statements::logic("Raised"), &[]);
        self.exprs.apply(raised, &[claim])
    }

    /// A method that only forwards to the closure's body has none.
    fn contract_text(&self, reading: &Reading<'a>) -> Result<String, Unsupported> {
        if self.forwards_to_body() || reading.shown.is_empty() {
            return Ok(String::new());
        }
        let mut text = format!("-- the contract of `{}`, from its body:\n", self.name);
        let mut printed = Printed::new();
        for it in &reading.shown {
            text.push_str(&self.changes_text(&mut printed, &it.known));
            let line = self.line_text(it.point)?;
            text.push_str(&format!("{}{line} : {}\n", it.label, self.text(it.term)));
            text.push_str(&it.advice);
            for part in &it.lost {
                text.push_str(&format!("  -- its `post` can't state {}\n", self.text(*part)));
            }
        }
        Ok(text)
    }
}

fn later_libraries(krate: &str) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for library in [
        Library::Src,
        Library::Given,
        Library::Invariants,
        Library::Goals,
        Library::Needs,
    ] {
        ids.push(library.path(krate).id());
    }
    ids
}
