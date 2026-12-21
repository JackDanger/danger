// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The drop of an `Option` or a `Result` has the guarantees of what it holds, so dropping an `Ok` asks
//! nothing of an error's drop. Another derived drop may have its fields', as `data/drops.rt` decides.

use crate::functions::Function;
use crate::names::{Library, logic};
use crate::terms::Selection;
use crate::{Error, Summary};
use antt::Term;
use types::{FunctionRef, HeadRef, Implementation, LangItem, OwnerRef};

/// The logic's names for its `total_if`, its `panics_only_if` and its `spec defaults`.
fn names_for(function: FunctionRef<'_>) -> Option<(&'static str, &'static str, &'static str)> {
    if matches!(function.get().implementation(), Implementation::Derived)
        && let OwnerRef::Impl(owner) = function.owner()
        && crate::is_drop(function)
        && let HeadRef::Named(ty) = owner.self_ty().head_ref()
    {
        return match ty.item().lang()? {
            LangItem::Option => Some(("OptionEnds", "OptionPanics", "option_defaults")),
            LangItem::Result => Some(("ResultEnds", "ResultPanics", "result_defaults")),
            _ => None,
        };
    }
    None
}

/// It is as if those three were written.
pub(super) fn summarize(function: FunctionRef<'_>, mut summary: Summary) -> Summary {
    if summary.is_marked_total && names_for(function).is_some() {
        summary.has_guarantees = true;
        summary.keeps_defaults = true;
    }
    summary
}

impl<'w, 'a> Function<'w, 'a> {
    /// One of the three, if this is such a drop. Its receiver is the variable after `this_call`.
    pub(super) fn by_contents(
        &mut self,
        keyword: &str,
        this_call: usize,
    ) -> Result<Option<Term>, Error> {
        let summary = self.summary;
        let (Some((ends, panics, defaults)), true) = (
            names_for(self.header),
            summary.is_marked_total,
        ) else {
            return self.by_fields(keyword, this_call);
        };

        let claim = if keyword == "total_if" {
            self.at_members(logic(ends), "drop-total_if", this_call)?
        } else if keyword == "panics_only_if" {
            self.at_members(logic(panics), "drop-allows", this_call)?
        } else {
            let law = self.at_members(logic(defaults), "drop-total_if", this_call)?;
            self.at_members(law, "drop-allows", this_call)?
        };
        Ok(Some(claim.apply(Term::Local(this_call.saturating_add(1)))))
    }

    fn by_fields(&mut self, keyword: &str, this_call: usize) -> Result<Option<Term>, Error> {
        let (OwnerRef::Impl(owner), summary) = (self.header.owner(), self.summary) else {
            return Ok(None);
        };
        let by_fields = self.written.summaries.by_fields(owner.id());
        if by_fields.counted.is_empty() || !crate::is_drop(self.header) {
            return Ok(None);
        }
        if keyword == "defaults" {
            return Ok(Some(logic("marks_are_kept")));
        }

        let (ends, own) = (keyword == "total_if", self.terms.scope.own());
        let (part, join) = if ends {
            ("drop-fields_end", "ByEither")
        } else {
            ("drop-fields_panic", "ByBoth")
        };
        let fields = self
            .terms
            .cite(
                Library::Contracts,
                owner.item(),
                part,
                &own,
                Selection::Plain,
            )?
            .apply(Term::Local(this_call))
            .apply(Term::Local(this_call.saturating_add(1)));
        if !summary.keeps_defaults {
            return Ok(Some(fields));
        }

        let marks = self.default_guarantee(summary, ends, this_call)?;
        Ok(Some(logic(join).apply(marks).apply(fields)))
    }

    /// Applies it to this member of each bound.
    fn at_members(&mut self, mut term: Term, name: &str, this_call: usize) -> Result<Term, Error> {
        for witness in self.terms.scope.assumed() {
            let member = Term::project(self.terms.members(&witness)?, name);
            term = term.apply(member.apply(Term::Local(this_call)));
        }
        Ok(term)
    }
}
