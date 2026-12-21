// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tells an author which statement has no rule, why, and what to prove by hand.

ghost { from Rattle.body.specs.Internal.Readers use HasNames };
ghost { from Rattle.body.specs.Ranges use CanStart, HasPoint, IsInRange };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.derivation.specs.Handles.Walk use IsAbout };
ghost { from RattleLemmas.Results use IfErr, IfOk, OnOk };

use base::{Name, Span};
use body::{Point, Ranged};
use borrowck::Solution;
use derivation::{Cause, Derivation, Reason, Rule, Source, derive_coroutine, derive_function};
use elaborate::{Elaborated, TypedBody};
use goals::{Plan, Planned};
use proof_terms::{Admitted, Blame, Proof, Unsupported, Written};

/// One body that the generator is given.
#[derive(Clone, Copy)]
pub struct Attempt<'a> {
    pub plan: &'a Plan<'a>,
    pub item: &'a Elaborated,
    pub function: &'a Planned,
    /// The name of the goal that it proves.
    pub goal: &'a str,
    pub body: &'a TypedBody,
    /// `None` if it isn't admitted among the plan's items.
    pub admitted: Option<Admitted<'a>>,
    pub solution: &'a Solution,
    /// The items that the function adds, with their levels.
    pub own: &'a [types::Item],
    pub levels: &'a levels::Solution,
    pub written: Option<Written<'a>>,
    /// What `Invariants.antt` exports.
    pub declared: &'a [String],
}

#[derive(Clone, Drop)]
pub struct Advice {
    pub span: Span,
    pub text: String,
}

impl<'a> Attempt<'a> {
    /// Also returns whether it leaves any statement to the author. If not, there is nothing to advise.
    #[never_panics]
    pub fn prove(&self) -> Result<(Proof, bool), Unsupported> {
        self.prove_with(&self.requested())
    }

    /// There is none for a body that isn't admitted, or for a statement whose clauses the author has given, unless that can't be proved by hand.
    #[never_panics]
    pub fn advise(&self, stopped: Option<(Point, &str)>, written: &Written<'_>) -> Vec<Advice> {
        if self.admitted.is_none() || self.solution.varies_in_code().is_some() {
            return Vec::new();
        }
        let function = self.body.ranged();
        let derivation = match self.derive(function, &self.requested()) {
            Ok(it) => it,
            Err(cause) => return vec![advice(function, cause, &self.no_statement_will_do(cause))],
        };

        let mut all = Vec::new();
        for step in derivation.steps() {
            let (&Rule::ByHand(cause, _), Some(name)) = (step.rule(), step.name()) else {
                continue;
            };
            match stopped {
                // Nobody wrote this body, so the author can't label a part of it.
                Some((point, _))
                    if point == step.point() && function.site(step.point()).span().start() == 0 => {
                    return vec![advice(function, cause, &self.whole_function())];
                }
                Some((point, what)) if point == step.point() => {
                    let remedy = self.something_larger(function, step.point(), what);
                    return vec![advice(function, cause, &remedy)];
                }
                None if !self.declared.contains(&format!("{}-{name}", self.name())) => {
                    let line = written.line(function.site(step.point()).span());
                    let subject = if step.point() == cause.point() {
                        String::from("it")
                    } else {
                        format!("the code around it, from line {line},")
                    };
                    all.push(advice(function, cause, &self.how_to_prove(&subject, name)));
                }
                _ => {}
            }
        }
        all
    }

    #[never_panics]
    fn name(&self) -> &'a str {
        self.function.name()
    }

    /// A block `'label` in `f` is proved by hand if `Invariants.antt` exports `f-label`.
    #[never_panics]
    fn requested(&self) -> Vec<Name> {
        let mut labels = Vec::new();
        for name in self.declared {
            if let Some(rest) = name.as_str().strip_prefix(self.name())
                && let Some(label) = rest.strip_prefix("-")
            {
                labels.push(Name::new(label));
            }
        }
        labels
    }

    #[never_panics]
    fn source(&self, function: Ranged<'a>) -> Source<'a>
        ensures { result.function.now ≡ read function }
    {
        let source = Source::new(self.plan.items(), self.own, function.function());
        match self.written {
            Some(written) => source.with_macros(written.macros),
            None => source,
        }
    }

    #[never_panics]
    fn derive(&self, function: Ranged<'a>, by_hand: &[Name]) -> Result<Derivation, Cause>
        requires ranged { IsInRange (read function) × CanStart (read function) }
        ensures steps { IfOk result (IsAbout (read function)) }
        ensures names { OnOk result (HasNames (read function)) }
        ensures cause { IfErr result λ it. HasPoint (read function) it.point }
    {
        let (source, _) = (self.source(function), function.on_cancel());
        match self.body.coroutine() {
            None => derive_function(source, self.solution, by_hand),
            Some(it) => derive_coroutine(source, it.is_linear(), self.solution, by_hand),
        }
    }

    #[never_panics]
    fn prove_with(&self, by_hand: &[Name]) -> Result<(Proof, bool), Unsupported> {
        let Some(admitted) = self.admitted else {
            let start = self.body.function().body().start();
            let (what, blame) = why_not_admitted(self.item.items());
            return Err(Unsupported(start, what, None, blame));
        };
        let function = self.body.ranged();
        if let Some(point) = self.solution.varies_in_code()
            && point.index() < function.on_cancel().end().index()
        {
            let span = function.site(point).span();
            return Err(Unsupported(
                point,
                "a lifetime that varies inside a function's type",
                Some(span),
                Blame::Program,
            ));
        }
        let derivation = match self.derive(function, by_hand) {
            Ok(it) => it,
            Err(cause) if cause.reason() == Reason::IllFormed => {
                let flaw = "internal error: the body or its lifetimes are ill formed";
                return Err(Unsupported(cause.point(), flaw, None, Blame::Compiler));
            }
            Err(cause) => {
                let span = function.site(cause.point()).span();
                let what = "a statement that has no rule";
                return Err(Unsupported(cause.point(), what, Some(span), Blame::Program));
            }
        };
        let proof = proof_terms::prove(
            self.plan,
            self.function,
            self.source(function),
            &derivation,
            self.written,
            admitted,
            self.levels,
        )?;
        let mut steps = derivation.steps().iter();
        Ok((proof, steps.any(|it| matches!(it.rule(), Rule::ByHand(..)))))
    }

    #[never_panics]
    fn how_to_prove(&self, subject: &str, suffix: &str) -> String {
        let name = format!("{}-{suffix}", self.name());
        format!(
            "prove {subject} by hand: give `{name} {{𝓁}} : {name}-given {{𝓁, _}}` in proofs/Invariants.antt"
        )
    }

    #[never_panics]
    fn whole_function(&self) -> String {
        format!("prove the function as `{}-by_hand` in proofs/", self.goal)
    }

    #[never_panics]
    fn no_statement_will_do(&self, cause: Cause) -> String {
        match cause.obstacle() {
            Some(obstacle) => format!(
                "it can't be proved by hand on its own, since {obstacle}\n{}",
                self.whole_function()
            ),
            None => self.whole_function(),
        }
    }

    /// The smallest labeled block around the statement that the generator can leave to its author.
    #[never_panics]
    fn something_larger(&self, function: Ranged<'_>, statement: Point, what: &str) -> String
        requires names { HasNames (read function) }
        requires statement { HasPoint (read function) statement }
    {
        for index in (0..statement.index()).rev() {
            let point = Point::from_index(index);
            if statement.index() < function.end_of(point).index()
                && let Some(label) = function.name(function.site(point)).strip_prefix("'")
            {
                let mut labels = self.requested();
                labels.push(Name::new(label));
                if self.prove_with(&labels).is_ok() {
                    return self.how_to_prove(&format!("the block `'{label}`"), label);
                }
            }
        }
        format!(
            "no proof can be generated yet for {what}\n{}",
            self.whole_function()
        )
    }
}

#[never_panics]
fn advice(function: Ranged<'_>, cause: Cause, remedy: &str) -> Advice
    requires { HasPoint (read function) cause.point }
{
    let start = if cause.reason() == Reason::Requested {
        ""
    } else {
        "no rule proves this statement: "
    };
    Advice {
        span: function.site(cause.point()).span(),
        text: format!("{start}{}\n{remedy}", cause.reason().message()),
    }
}

#[never_panics]
fn why_not_admitted(local: &[types::Item]) -> (&'static str, Blame) {
    for item in local {
        if item.is_foreign_function() {
            let what = "a function that calls through an `extern \"C\" fn` pointer";
            return (what, Blame::Program);
        }
    }
    let flaw = "internal error: a body doesn't fit the items that its proof is about";
    (flaw, Blame::Compiler)
}
