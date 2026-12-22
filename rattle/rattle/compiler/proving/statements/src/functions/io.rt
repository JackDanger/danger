// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The clauses named `io`.

use crate::Error;
use crate::clauses::{self, all_of};
use crate::entry::{is_main, with_its_call};
use crate::functions::Function;
use crate::names::{Named, logic};
use crate::stating::Stated;
use crate::terms::Selection;
use antt::Term;

fn events_type() -> Term {
    let event = Term::global(
        &base::ItemPath::root("RattleDenotation").child("Platform"),
        "Exchange",
    );
    Term::global(&base::ItemPath::root("std").child("List"), "List").apply(event)
}

impl<'w, 'a> Function<'w, 'a> {
    /// `f-io-always T .. ghosts old now this-call x ..`. The `requires` has no `now`.
    pub(super) fn define_io_clause(
        &mut self,
        stated: &mut Stated,
        keyword: &str,
    ) -> Result<(), Error> {
        let mut clause = clauses::io_clause(self.written, keyword);
        if keyword != "always" {
            clause = logic("Both")
                .apply(all_of(self.written, keyword)?)
                .apply(clause);
        }
        self.define_with_io(stated, keyword, "as-written", clause)?;

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghost_parameters(binders.len())?;
        let values = self.io_binders(ghosts, keyword)?;
        self.define_raised(stated, &format!("io-{keyword}"), binders, values);
        Ok(())
    }

    /// `f-io-ensures-plain` and `f-io-ensures-alone`, by which a caller's goals give a lone clause its name.
    pub(super) fn define_io_halves(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let plain = all_of(self.written, "ensures")?;
        self.define_with_io(stated, "ensures", "plain", plain)?;
        let alone = clauses::io_clause(self.written, "ensures");
        self.define_with_io(stated, "ensures", "alone", alone)
    }

    fn define_with_io(
        &mut self,
        stated: &mut Stated,
        keyword: &str,
        part: &str,
        clause: Term,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, names) = self.ghost_parameters(binders.len())?;
        let count = binders.len();
        let bound = |after_ghosts: usize| Term::Local(count.saturating_add(after_ghosts));
        let (old, later, this_call) = (bound(1), bound(2), bound(3));
        let call = bound(if keyword == "requires" { 2 } else { 3 });
        let names = with_its_call(self.written.item.get(), names, call);

        let values = self.io_binders(ghosts, keyword)?;

        let with_io = if keyword == "requires" {
            Term::let_in("io", logic("io_before").apply(old), clause)
        } else if keyword == "always" {
            logic("after_step")
                .apply(old)
                .apply(later)
                .apply(Term::lambda("io", clause))
        } else if is_main(self.written.item.get()) {
            logic("at_exit_of_main")
                .apply(later)
                .apply(this_call)
                .apply(Term::lambda("io", clauses::io_clause(self.written, "always")))
                .apply(Term::lambda("io", clause))
        } else {
            Term::let_in("io", logic("io_after").apply(old).apply(later), clause)
        };

        let body = values.lambdas(self.members_in_scope()?.into_lets(names.into_lets(with_io)));
        self.written.define(
            stated,
            self.library,
            &format!("io-{keyword}-{part}"),
            binders,
            values.into_pis(Term::UniverseOfBody),
            body,
        );
        Ok(())
    }

    fn io_binders(&mut self, ghosts: Named, keyword: &str) -> Result<Named, Error> {
        let first = ghosts.with("io-old", events_type());
        if keyword == "requires" {
            self.value_binders(first, false)
        } else if keyword == "always" {
            self.value_binders(first.with("io-later", logic("Step")), false)
        } else {
            let name = if is_main(self.written.item.get()) {
                "_"
            } else {
                "this-call"
            };
            let later = first.with("io-later", events_type());
            self.parameter_binders(later.with(name, logic("AtReturn")), true)
        }
    }
}
