// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A spec that names its function's other clauses, as in `λ run. total_if T L requires run ensures`.
//! It says only when the function ends and what it may do.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::clauses::{has_attribute, is_marked, on_one_line, plain_clauses, spec_beside};
use crate::entry::is_main;
use crate::functions::{Function, Role};
use crate::names::{Named, logic};
use crate::stating::{Stated, Written};
use crate::summary::Wording;
use crate::terms::Selection;
use crate::traits::generic_methods::is_generic_method;
use crate::{Error, Summary};
use antt::{Form, Part, Term};
use types::{FunctionRef, Implementation};

/// The wording that a function has if no mark could say when it ends.
const ENDING: &str = "total_if-by-spec";

/// The same, if it limits only panics.
pub(super) const PANICS: &str = "panics_only_if-by-spec";

#[derive(Clone, Copy)]
enum Said {
    /// It may run forever, or do anything.
    Nothing,
    /// What a mark says.
    AsBounds,
    OnlyOfPanics,
    Other,
}

/// What it says of ending, and then of effects.
fn read(text: &str) -> Option<(Said, Said)>
    panics_only_if { AnttMayPanic }
{
    let nodes = antt::parse(text);
    let Form::Lambda(triple) = Part::whole(nodes.as_slice()).form() else {
        return None;
    };
    let Form::Applied(head, arguments) = triple.form() else {
        return None;
    };

    let (ending, limit, pre, run, post) = match arguments.as_slice() {
        [limit, pre, run, post] if head == "partial" => (Said::Nothing, *limit, *pre, *run, *post),
        [limit, pre, run, post] if head == "total" => (Said::Other, *limit, *pre, *run, *post),
        [ends, limit, pre, run, post] if head == "total_if" => (
            of_ending(*ends),
            *limit,
            *pre,
            *run,
            *post,
        ),
        _ => return None,
    };
    if !pre.is_name("requires")
        || !matches!(run.form(), Form::Variable(0))
        || !post.is_name("ensures")
    {
        return None;
    }
    Some((ending, of_limit(limit)))
}

fn of_ending(ends: Part<'_>) -> Said {
    if is_of_this_call(ends.body().0, "bounds-end") {
        Said::AsBounds
    } else {
        Said::Other
    }
}

fn of_limit(limit: Part<'_>) -> Said {
    let body = limit.body().0;
    if body.is_name("any_effects") {
        return Said::Nothing;
    }
    match only_argument_of(body, "panics_only_if") {
        Some(cause) if is_of_this_call(cause, "bounds-panic") => Said::AsBounds,
        Some(_) => Said::OnlyOfPanics,
        None => Said::Other,
    }
}

/// The call is bound just inside the run.
fn is_of_this_call(part: Part<'_>, name: &str) -> bool {
    match only_argument_of(part, name) {
        Some(call) => matches!(call.form(), Form::Variable(1)),
        None => false,
    }
}

/// An operator that is a word parses as more arguments.
fn only_argument_of<'a>(part: Part<'a>, name: &str) -> Option<Part<'a>> {
    match part.head() {
        Some((_, 1)) => part.argument_of(name),
        _ => None,
    }
}

/// Such a spec replaces its crate's marks. One that says what a mark does gets that mark's summary.
pub(super) fn summarize(item: Option<syntax::Item<'_>>, mut summary: Summary) -> Summary
    panics_only_if { AnttMayPanic }
{
    let Some(text) = spec_beside(item) else {
        return summary;
    };
    let Some((ending, limit)) = read(text.as_str()) else {
        return summary;
    };

    summary.may_be_total = !matches!(ending, Said::Nothing);
    summary.never_panics = matches!(limit, Said::AsBounds);
    summary.is_marked_total = summary.never_panics && matches!(ending, Said::AsBounds);
    summary.has_limit = matches!(limit, Said::Other);
    summary.has_guarantees = summary.has_limit;

    if summary.may_be_total && !summary.is_marked_total {
        summary.has_guarantees = true;
        summary.wordings.push(Wording::unparsed(ENDING, ""));

        // It isn't lifted as a clause is, so no proof may go by its parse.
        let ends = antt::arguments(text.as_str(), "total_if", 0)
            .pop()
            .unwrap_or(String::from("⊤"));
        summary
            .wordings
            .push(Wording::unparsed("total_if", &on_one_line(&ends)));
    }
    if matches!(limit, Said::OnlyOfPanics) {
        summary.has_guarantees = true;
        summary.wordings.push(Wording::unparsed(PANICS, ""));

        let cause = antt::arguments(text.as_str(), "panics_only_if", 0)
            .pop()
            .unwrap_or(String::new());
        summary
            .wordings
            .push(Wording::unparsed("panics_only_if", &on_one_line(&cause)));
    }
    summary
}

pub(super) fn says(summary: &Summary, part: &str) -> bool {
    for wording in &summary.wordings {
        if wording.part.as_str() == part {
            return true;
        }
    }
    false
}

pub(super) fn check(
    written: &Written<'_>,
    function: FunctionRef<'_>,
    summary: &Summary,
    role: &Role<'_>,
    text: syntax::Term<'_>,
) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    if read(text.as_str()).is_none() || !is_spelled_plainly(text.as_str()) {
        return Err(Error::NotOneTripleOfClauses);
    }
    if summary.reads_alive() {
        return Err(Error::AliveInSpec);
    }

    let (signature, item) = (function.get(), written.item.get());
    let is_its_own = match role {
        Role::Function => true,
        Role::TraitMethod(..) => false,
        Role::ImplMethod(..) => !crate::is_supplied(function)
            && !matches!(signature.implementation(), Implementation::Derived),
    };
    if !is_its_own
        || !signature.has_body()
        || signature.is_async()
        || signature.is_asm()
        || item.is_foreign_function()
        || item.is_linked()
        || is_main(item) && summary.is_unconfined
    {
        return Err(Error::MisplacedSpecOfClauses);
    }

    if is_marked(written.syntax)
        || has_attribute(written.syntax, "never_panics")
        || !plain_clauses(written.syntax, "total_if").is_empty()
        || !plain_clauses(written.syntax, "panics_only_if").is_empty()
        || summary.has_rows
        || summary.keeps_defaults
    {
        return Err(Error::MarkBesideSpec);
    }
    let takes_only_marks = is_main(item)
        || matches!(role, Role::ImplMethod(..)) && is_generic_method(function);
    if summary.has_guarantees && takes_only_marks {
        return Err(Error::NotSpecOfMark);
    }
    if summary.has_limit && crate::allowance_of(summary).restricts() {
        return Err(Error::SpecUnderAllowance);
    }
    super::specs::check_binders(written, function, summary, text)
}

/// A description compares the text, so it takes no other spelling.
fn is_spelled_plainly(text: &str) -> bool {
    let packed = text.replace(" ", "").as_str().replace("\n", "");
    let whole = packed.as_str();
    let has_head = whole.starts_with("λrun.partial(")
        || whole.starts_with("λrun.total(")
        || whole.starts_with("λrun.total_if(");
    has_head
        && whole.ends_with(")requiresrunensures")
        && !text.contains("--")
        && !text.contains("{-")
        && !text.contains("\t")
}

fn claim_of_call() -> Term {
    Named::new()
        .with("_", logic("ThisCall"))
        .into_pis(Term::UniverseAboveLevel(0))
}

impl<'w, 'a> Function<'w, 'a> {
    /// `f-spec-rule`. A spec that a mark could say needs none.
    pub(super) fn define_spec_beside(&mut self, stated: &mut Stated) -> Result<(), Error> {
        if let Some(text) = spec_beside(self.written.syntax)
            && self.summary.has_guarantees
        {
            self.define_spec_text(stated, text)?;
            self.define_spec_rule(stated)?;
        }
        Ok(())
    }

    /// The spec's `total_if`, `panics_only_if` or `allows`, as a function of any ghosts and the values.
    pub(super) fn part_of_spec(&mut self, keyword: &str) -> Result<Term, Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghosts_of_guarantees(binders.len())?;
        let rule = self.at_own_variables("spec-rule", &binders, &ghosts);
        if keyword != "panics_only_if" {
            return Ok(ghosts.lambdas(Term::project(rule, keyword)));
        }

        let this_call = binders.len().saturating_add(ghosts.len());
        let values = self.value_binders(ghosts, false)?;
        let mut limit = Term::project(rule, "allows");
        for variable in this_call..binders.len().saturating_add(values.len()) {
            limit = limit.apply(Term::Local(variable));
        }
        Ok(values.lambdas(limit.apply(logic("panic"))))
    }

    /// `f-spec-as-written` takes the four names and the run.
    fn define_spec_text(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<(), Error> {
        let mut body = self.written.snippet(text);
        for (head, ends) in [("partial", "Never"), ("total", "Trivial")] {
            let as_rule = self
                .at_spec_types("as_rule")?
                .apply(self.for_any_arguments(ends)?);
            body = Term::let_in(head, as_rule, body);
        }
        body = Term::let_in("total_if", self.at_spec_types("as_rule")?, body);

        let four = Named::new()
            .with("bounds-end", claim_of_call())
            .with("bounds-panic", claim_of_call())
            .with("requires", self.type_of_condition()?)
            .with("ensures", self.type_of_condition()?);
        let of_run = Named::new()
            .with("_", logic("Trivial"))
            .into_pis(self.at_spec_types("Rule")?);

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, names) = self.ghosts_of_guarantees(binders.len())?;
        body = ghosts.lambdas(
            self.members_in_scope()?
                .into_lets(names.into_lets(four.lambdas(body))),
        );
        let ty = ghosts.into_pis(four.into_pis(of_run));
        self.written
            .define(stated, self.library, "spec-as-written", binders, ty, body);
        Ok(())
    }

    /// Its description shows that the guarantees don't use `requires` or `ensures`, so any condition will do.
    fn define_spec_rule(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghosts_of_guarantees(binders.len())?;
        let this_call = binders.len().saturating_add(ghosts.len());

        let rule = self
            .at_own_variables("spec-as-written", &binders, &ghosts)
            .apply(Term::lambda("this-call", self.guarantee_of_bounds(true, this_call)?))
            .apply(Term::lambda("this-call", self.guarantee_of_bounds(false, this_call)?))
            .apply(self.for_any_arguments("Trivial")?)
            .apply(self.for_any_arguments("Trivial")?)
            .apply(logic("no_ghosts"));

        let body = ghosts.lambdas(rule);
        let ty = ghosts.into_pis(self.at_spec_types("Rule")?);
        self.written
            .define(stated, self.library, "spec-rule", binders, ty, body);
        Ok(())
    }

    fn at_spec_types(&mut self, name: &str) -> Result<Term, Error> {
        Ok(
            logic(name)
                .apply(self.type_of_condition()?)
                .apply(self.type_of_limit()?)
                .apply(self.type_of_condition()?),
        )
    }

    fn type_of_condition(&mut self) -> Result<Term, Error> {
        Ok(
            self.value_binders(Named::new(), false)?
                .into_pis(Term::UniverseAboveLevel(0)),
        )
    }

    fn for_any_arguments(&mut self, answer: &str) -> Result<Term, Error> {
        Ok(
            self.value_binders(Named::new(), false)?
                .lambdas(logic(answer)),
        )
    }
}
