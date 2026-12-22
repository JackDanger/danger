// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims at the logic's level, and the authors' claims that they are lifted from.

use crate::terms::expr::{Binder, Expr, Exprs, Node};
use crate::terms::rewrite::Rewrite;
use crate::terms::rows::{Key, Rows, mix};
use crate::terms::stored::{Part, share};

/// A term's number, with another term.
#[derive(Clone, Drop)]
struct Noted {
    number: u32,
    other: Part,
}

impl Key<Noted> for Expr<'_> {
    fn hash(&self) -> u64 {
        mix(0, self.number as u64)
    }

    fn is_of(&self, row: &Noted) -> bool {
        self.number == row.number
    }
}

fn note(rows: &Rows<Noted>, term: Expr<'_>, other: Expr<'_>) {
    let row = Noted {
        number: term.number,
        other: share(other),
    };
    rows.add(&term, row);
}

#[derive(Drop)]
pub(crate) struct Levels {
    /// Each claim's head that is at the logic's level, with the head that has the author's text.
    raised: Rows<Noted>,
    /// Each λ that `convert` made, with itself.
    converting: Rows<Noted>,
}

impl Levels {
    pub(super) fn new() -> Self {
        Levels {
            raised: Rows::new(),
            converting: Rows::new(),
        }
    }
}

impl Exprs {
    /// antt can't type an applied λ with no known type, so applying a λ from `convert` substitutes instead.
    pub(super) fn apply_one<'a>(&'a self, function: Expr<'a>, argument: Expr<'a>) -> Expr<'a> {
        let mut inner = function;
        while let Node::Given(_, _, body) = self.node(inner) {
            inner = body;
        }
        let Node::Lambda(binder, body) = self.node(inner) else {
            return self.add(Node::Apply(function, argument));
        };
        if self.levels.converting.find(&inner).is_none() {
            return self.add(Node::Apply(function, argument));
        }

        let (mut givens, mut outer) = (Vec::new(), function);
        while let Node::Given(name, value, rest) = self.node(outer) {
            givens.push((name, value));
            outer = rest;
        }
        let mut applied = self.add(Node::Given(binder, argument, body));
        while let Some((name, value)) = givens.pop() {
            applied = self.add(Node::Given(name, value, applied));
        }
        applied
    }

    fn converting<'a>(&'a self, binder: Binder<'a>, body: Expr<'a>) -> Expr<'a> {
        let function = self.lambda(binder, body);
        note(&self.levels.converting, function, function);
        function
    }

    /// A claim at or below the logic's level, at that level.
    pub(crate) fn raised<'a>(&'a self, claim: Expr<'a>) -> Expr<'a> {
        self.call("RaisedFact", &[claim])
    }

    pub(crate) fn lifted<'a>(&'a self, value: Expr<'a>) -> Expr<'a> {
        self.value(&[("lower", value)])
    }

    pub(crate) fn lowered<'a>(&'a self, lifted: Expr<'a>) -> Expr<'a> {
        self.field(lifted, "lower")
    }

    pub(crate) fn note_raised<'a>(&'a self, raised: Expr<'a>, written: Expr<'a>) {
        note(&self.levels.raised, self.head(raised), self.head(written));
    }

    /// The same, for a head that takes only what `written` still takes.
    pub(crate) fn note_raised_from<'a>(&'a self, head: Expr<'a>, written: Expr<'a>) {
        note(&self.levels.raised, head, written);
    }

    fn head<'a>(&'a self, mut expr: Expr<'a>) -> Expr<'a> {
        while let Node::Apply(function, _) = self.node(expr) {
            expr = function;
        }
        expr
    }

    /// The author's claim, if this one is `Raised` from it.
    pub(crate) fn written<'a>(&'a self, claim: Expr<'a>) -> Option<Expr<'a>> {
        if claim == self.library("Never") {
            return Some(self.library("Empty"));
        }
        if let Node::Apply(function, argument) = self.node(claim)
            && function == self.library("RaisedFact")
        {
            return Some(argument);
        }

        let mut written = &self.levels.raised.find(&self.head(claim))?.other;
        let (mut arguments, mut rest) = (Vec::new(), claim);
        while let Node::Apply(function, argument) = self.node(rest) {
            arguments.push(argument);
            rest = function;
        }
        while let Some(argument) = arguments.pop() {
            written = self.add(Node::Apply(written, argument));
        }
        Some(written)
    }

    /// The claim with each lifted part replaced by the author's text. Other forms than these stay lifted.
    pub(crate) fn as_written<'a>(&'a self, claim: Expr<'a>) -> Expr<'a> {
        let mut rewrite = Rewrite::of(self, claim);
        while let Some(part) = rewrite.next() {
            if let Some(written) = self.written(part) {
                rewrite.put(written);
                continue;
            }
            if let Some((given, wanted)) = self.split(part, "AtEveryEvent")
                && !matches!(
                    (self.node(given), self.node(wanted)),
                    (Node::Lambda(..), Node::Lambda(..))
                )
            {
                rewrite.put(part);
                continue;
            }
            match self.node(part) {
                Node::Pi(..) => rewrite.enter(),
                Node::Lambda(..) => rewrite.enter_last(),
                Node::Apply(function, _) if self.joins_claims(function) => rewrite.enter_last(),
                Node::Apply(function, _) if self.joins_claims(self.function_of(function)) => {
                    rewrite.enter()
                }
                _ if self.split(part, "AtAnyLimit").is_some() => rewrite.enter_last(),
                _ => rewrite.put(part),
            }
        }
        rewrite.result()
    }

    /// Whether it takes two claims, or two families of them.
    fn joins_claims<'a>(&'a self, head: Expr<'a>) -> bool {
        ["Entails", "Besides", "Both", "AtEveryEvent"]
            .iter()
            .any(|name| head == self.library(name))
    }

    fn function_of<'a>(&'a self, expr: Expr<'a>) -> Expr<'a> {
        match self.node(expr) {
            Node::Apply(function, _) => function,
            _ => self.unit(),
        }
    }

    /// Turns a proof of the claim as it is written into one of the claim, or back.
    pub(crate) fn convert<'a>(&'a self, claim: Expr<'a>, proof: Expr<'a>, is_up: bool) -> Expr<'a> {
        let (mut tasks, mut done) = (vec![Task::Convert(claim, proof, is_up)], Vec::new());
        while let Some(task) = tasks.pop() {
            match task {
                Task::Convert(claim, proof, is_up) => {
                    if let Some(result) = self.begin_converting(claim, proof, is_up, &mut tasks) {
                        done.push(result);
                    }
                }
                Task::Conclude(claim, function, is_up) => {
                    let given = done.pop().unwrap_or(function);
                    tasks.push(Task::Convert(claim, self.apply(function, &[given]), is_up));
                }
                Task::Pair => {
                    let (second, first) = (
                        done.pop().unwrap_or(proof),
                        done.pop().unwrap_or(proof),
                    );
                    done.push(self.pair(first, second));
                }
                Task::Bind(binder, substitutes) => {
                    let body = done.pop().unwrap_or(proof);
                    done.push(if substitutes {
                        self.converting(binder, body)
                    } else {
                        self.lambda(binder, body)
                    });
                }
            }
        }
        done.pop().unwrap_or(proof)
    }

    /// The result, or else nothing, and what is left to do goes on `tasks` with the first of it last.
    fn begin_converting<'a>(
        &'a self,
        claim: Expr<'a>,
        proof: Expr<'a>,
        is_up: bool,
        tasks: &mut Vec<Task<'a>>,
    ) -> Option<Expr<'a>> {
        if self.as_written(claim) == claim {
            return Some(proof);
        }
        if self.written(claim).is_some() {
            return Some(if is_up {
                self.lifted(proof)
            } else {
                self.lowered(proof)
            });
        }

        if let Some((first, second)) = self
            .split(claim, "Besides")
            .or_else(|| self.split(claim, "Both"))
        {
            tasks.push(Task::Pair);
            tasks.push(Task::Convert(second, self.field(proof, "1"), is_up));
            tasks.push(Task::Convert(first, self.field(proof, "0"), is_up));
            return None;
        }
        if let Some((_, each)) = self.split(claim, "AtAnyLimit")
            && let Node::Lambda(limit, body) = self.node(each)
        {
            let within = self.fresh("within");
            let at = self.apply(proof, &[self.bound(limit), self.bound(within)]);
            tasks.push(Task::Bind(limit, true));
            tasks.push(Task::Bind(within, true));
            tasks.push(Task::Convert(body, at, is_up));
            return None;
        }
        if let Some((given, wanted)) = self.split(claim, "AtEveryEvent")
            && let (Node::Lambda(now, premise), Node::Lambda(_, conclusion)) = (
                self.node(given),
                self.node(wanted),
            )
        {
            let (held, at) = (self.fresh("premise"), self.apply(proof, &[self.bound(now)]));
            tasks.push(Task::Bind(now, false));
            tasks.push(Task::Bind(held, false));
            tasks.push(Task::Conclude(conclusion, at, is_up));
            tasks.push(Task::Convert(premise, self.bound(held), !is_up));
            return None;
        }

        let (binder, domain, codomain) = match (self.split(claim, "Entails"), self.node(claim)) {
            (Some((premise, conclusion)), _) => (self.fresh("premise"), premise, conclusion),
            (None, Node::Pi(binder, domain, codomain)) => (binder, domain, codomain),
            _ => return Some(proof),
        };
        tasks.push(Task::Bind(binder, true));
        tasks.push(Task::Conclude(codomain, proof, is_up));
        tasks.push(Task::Convert(domain, self.bound(binder), !is_up));
        None
    }
}

/// A step of `convert`.
#[derive(Clone, Copy)]
enum Task<'a> {
    /// A claim, its proof, and which way to turn it.
    Convert(Expr<'a>, Expr<'a>, bool),
    /// The same, for the proof that this function gives of the latest result.
    Conclude(Expr<'a>, Expr<'a>, bool),
    Pair,
    /// With whether applying the λ substitutes.
    Bind(Binder<'a>, bool),
}
