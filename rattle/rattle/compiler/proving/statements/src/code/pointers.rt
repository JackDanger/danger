// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers.

use crate::Error;
use crate::names::{logic, quote_index};
use crate::scope::Value;
use crate::scope::implicit::at_levels;
use crate::scope::related::related_in_pointer;
use crate::terms::Terms;
use crate::writing::{After, Draft, Wanted, draft, draft_list, value_type};
use antt::Term;
use types::{LangItem, TraitRef};

impl<'a> Terms<'a> {
    pub(crate) fn draft_function_source(&self, binds: u32, function: &Value<'a>) -> Draft<'a> {
        let signature = sources_under_regions(&function.arguments().values);
        draft(logic("fn_with"))
            .apply(self.pointer_is_total(function))
            .apply(self.pointer_measure(function))
            .apply(quote_index(binds))
            .apply(
                self.draft_related(&related_in_pointer(function))
                    .lambda("κ"),
            )
            .apply(draft_list(signature).lambda("κ"))
            .apply(self.draft_pointer_members(function).lambda("κ"))
    }

    /// A function pointer's `pre` and `post`.
    pub fn pointer_members(&mut self, function: &Value<'a>) -> Result<Term, Error> {
        self.write(self.draft_pointer_members(function))
    }

    pub(crate) fn draft_pointer_members(&self, function: &Value<'a>) -> Draft<'a> {
        match self.choice_for(function) {
            Some(members) => draft(members),
            None => over_signature("promising_nothing", function),
        }
    }

    pub(crate) fn pointer_members_type(&mut self, function: &Value<'a>) -> Result<Term, Error> {
        self.write(over_signature("PointerMembers", function))
    }

    /// The members of one of the `Fn` traits, for a function pointer.
    pub(crate) fn draft_pointer_as_closure(
        &self,
        of: TraitRef<'a>,
        function: &Value<'a>,
    ) -> Result<Draft<'a>, Error> {
        let first = of.methods().first().copied();
        let (method, lang) = (
            first.ok_or(Error::IncompleteCore)?.item().name(),
            of.item().lang(),
        );

        let mut post = self.draft_pointer_members(function).project("post");
        if lang == Some(LangItem::FnMut) {
            post = draft(logic("leaving_it_alone")).apply(post);
        }

        let mark = match lang {
            Some(LangItem::Fn) => Term::project(Term::Innermost(0), "now"),
            Some(LangItem::FnMut) => Term::project(Term::Innermost(0), "old"),
            _ => Term::Innermost(0),
        };
        let allows = self
            .draft_pointer_members(function)
            .project("allows")
            .apply(mark);

        let never = Term::lambda("_", Term::lambda("_", Term::lambda("_", logic("Never"))));
        Ok(Draft::record(vec![
            (
                String::from("pre"),
                self.draft_pointer_members(function).project("pre"),
            ),
            (String::from("post"), post),
            (format!("{method}-total_if"), draft(never)),
            (
                format!("{method}-allows"),
                allows.lambda("receiver").lambda("_"),
            ),
            (String::from("is-large"), draft(logic("large"))),
        ]))
    }

    pub(crate) fn draft_under_regions(&mut self, inner: Draft<'a>) -> Draft<'a> {
        let outer = self.surroundings();
        self.function_types = self.function_types.saturating_add(1);
        inner.then(After::Restore(outer))
    }
}

/// Applies a definition to the values of the tuple of parameters, and of the result.
fn over_signature<'a>(name: &str, function: &Value<'a>) -> Draft<'a> {
    let at = function.arguments();
    let mut parameters = Vec::new();
    for parameter in at.values.iter().skip(1) {
        parameters.push(value_type(parameter));
    }
    draft(at_levels(logic(name), function.levels()))
        .apply(draft(logic("TupleOf")).apply(draft_list(parameters)))
        .apply(at.value(0).map(|output| value_type(&output)))
}

fn sources_under_regions<'a>(types: &[Value<'a>]) -> Vec<Draft<'a>> {
    let mut sources = Vec::new();
    for ty in types {
        sources.push(Draft::Wanted(Wanted::SourceUnderRegions(ty.clone())));
    }
    sources
}
