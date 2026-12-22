// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn` is an ordinary function that returns an opaque type.
//!
//! Its `requires` is the call's. Its other clauses are about the future, so they go in `f-clauses`, and the
//! call ensures that the future keeps them. The call runs none of the body, so it is total.

use crate::clauses::{plain_clauses, raised};
use crate::functions::Function;
use crate::names::{Library, Named, logic};
use crate::opaque::opaque_type_of;
use crate::scope::{Value, find_impl};
use crate::stating::Stated;
use crate::terms::Selection;
use crate::{Error, Summaries, Summary};
use antt::Term;
use base::ItemPath;
use types::{
    DataRef, FunctionRef, FutureRef, Head, ItemRef, KindRef, LangItem, PartRef, TraitImplRef,
    TraitRef,
};

const FUTURE_MEMBERS: [&str; 5] = [
    "reaches",
    "poll-total_if",
    "poll-allows",
    "finish-total_if",
    "finish-allows",
];

const DROP_MEMBERS: [&str; 3] = ["dropped", "drop-total_if", "drop-allows"];

/// The index of `Output` among the parts of `Future`.
const OUTPUT: u32 = 1;

/// A future's impls that have members: of `Future`, and then of `Drop` unless it is linear.
pub(crate) fn impls_of<'a>(future: DataRef<'a>) -> Vec<TraitImplRef<'a>> {
    let (items, mut impls) = (future.item().items(), Vec::new());
    for name in ["impl-Future", "impl-Drop"] {
        if let Some(item) = items.get().find_child(future.id(), name) {
            impls.extend(find_impl(items, item.id()));
        }
    }
    impls
}

/// An `async fn` and its future's methods are all summarized from its source. This gives each its share.
pub(crate) fn share_of(header: FunctionRef<'_>, mut written: Summary) -> Summary {
    let function = header.item().get();
    if header.get().is_async() {
        written.may_be_total = true;
        written.has_ensures = true;
        written.ensures_fields.clear();
    } else if opaque_type_of(header.item()).is_some() {
        if function.name() == "finish" {
            written.may_be_total = true;
            written.is_marked_total = true;
        }
        written.never_panics = written.never_panics || written.is_marked_total;
        written.has_requires = false;
        written.has_ensures = false;
        written.ghosts.clear();
        written.requires_fields.clear();
        written.ensures_fields.clear();
    }
    written
}

/// An `async fn`'s body runs in its future's `poll`, so that says what the body promises.
pub(crate) fn poll_summary<'a>(
    summaries: &'a Summaries,
    function: ItemRef<'_>,
) -> Option<&'a Summary> {
    let KindRef::Function(it) = function.kind() else {
        return None;
    };
    summaries.find(it.future()?.polls.implementation.id().child("poll"))
}

/// Whether it is a supertrait of one of these, and another has its name.
fn yields_name(of: TraitRef<'_>, all: &[TraitRef<'_>]) -> bool {
    let (mut has_namesake, mut is_a_supertrait) = (false, false);
    for other in all {
        if other.id() != of.id() && other.item().name() == of.item().name() {
            has_namesake = true;
        }
        for part in other.parts() {
            if let PartRef::Witness(bound) = part
                && matches!(bound.subject.head(), Head::Parameter(0))
                && bound.of.id() == of.id()
            {
                is_a_supertrait = true;
            }
        }
    }
    has_namesake && is_a_supertrait
}

impl<'w, 'a> Function<'w, 'a> {
    /// An `ensures` calls the members of a returned `impl Trait` `result-Trait`.
    pub(crate) fn result_members(&mut self, keyword: &str) -> Result<Named, Error> {
        let (own, mut names) = (self.terms.scope.own(), Named::new());
        if keyword != "ensures" {
            return Ok(names);
        }

        let (mut returned, mut traits) = (Vec::new(), Vec::new());
        for real in self.header.returned_witnesses() {
            let witness = self.terms.scope.evaluate(real, &own)?;
            let (of, _) = self.terms.scope.bound_of(&witness)?;
            returned.push((of, witness));
            traits.push(of);
        }

        for (of, witness) in &returned {
            let name = format!("result-{}", of.item().name());
            if !of.get().is_marker() && self.ensures_mention(&name) && !yields_name(*of, &traits) {
                names.push(&name, self.terms.members(witness)?);
            }
        }
        Ok(names)
    }

    fn ensures_mention(&self, name: &str) -> bool {
        plain_clauses(self.written.syntax, "ensures")
            .iter()
            .any(|clause| clause.text().as_str().contains(name))
    }

    /// Defines `f-clauses`, and the call's `ensures`, `total_if` and `allows`.
    pub(crate) fn define_promises(
        &mut self,
        stated: &mut Stated,
        returned: &FutureRef<'a>,
    ) -> Result<(), Error> {
        let (written, future, drop) = (self.written, returned.polls, returned.drops.clone());

        if drop.is_none() && !plain_clauses(written.syntax, "canceled").is_empty() {
            return Err(Error::CanceledLinearFuture);
        }
        self.define_async_clauses(stated, future)?;
        self.define_async_ensures(stated, future, drop)?;

        for (keyword, claim) in [("total_if", "Trivial"), ("panics_only_if", "Never")] {
            let binders = self.terms.bind(Selection::Plain, 0)?;
            written.define(
                stated,
                self.library,
                keyword,
                self.value_binders(binders, false)?,
                Term::UniverseAboveLevel(0),
                logic(claim),
            );
        }
        self.define_limit_by_panics(stated)
    }

    /// `f-clauses T .. x ..`. Its `this-call` is a poll or the drop.
    fn define_async_clauses(
        &mut self,
        stated: &mut Stated,
        future: TraitImplRef<'a>,
    ) -> Result<(), Error> {
        let written = self.written;
        let generics = self.terms.bind(Selection::Plain, 0)?;
        let binders = self.parameter_binders(generics, false)?;
        let names = self.names_for_future(&binders)?;
        let this_call = binders.len().saturating_add(names.len());

        let mut clauses = Named::new()
            .with(
                "ensures",
                Term::lambda(
                    "result",
                    raised(written, &plain_clauses(written.syntax, "ensures"))?,
                ),
            )
            .with(
                "canceled",
                raised(written, &plain_clauses(written.syntax, "canceled"))?,
            );

        let poll = written
            .summaries
            .required(future.implementation.id().child("poll"))?;
        for keyword in ["total_if", "panics_only_if"] {
            let is_written = !plain_clauses(written.syntax, keyword).is_empty();
            let claim = if is_written {
                raised(written, &plain_clauses(written.syntax, keyword))?
            } else {
                self.default_guarantee(poll, keyword == "total_if", this_call)?
            };

            let (field, claim) = if keyword == "total_if" {
                (keyword, claim)
            } else if is_written || poll.never_panics {
                ("allows", logic("panics_only_if").apply(claim))
            } else {
                ("allows", logic("any_effects"))
            };
            clauses.push(field, Term::lambda("this-call", claim));
        }

        let ty = promises("AsyncClauses").apply(self.output_type(future)?);
        written.define(
            stated,
            self.library,
            "clauses",
            binders,
            ty,
            names.into_lets(clauses.into_record()),
        );
        self.define_lone_ensures(stated, future)
    }

    /// What a clause about the future sees beside these binders. A block's last is its captures.
    fn names_for_future(&mut self, binders: &Named) -> Result<Named, Error> {
        let last = binders.len().saturating_sub(1);
        let captures = crate::closures::names_in_block(self.written, &self.terms, last)?;
        Ok(self.members_in_scope()?.then(captures))
    }

    /// `f-awaited T .. x .. result`, by which a caller's goals give a lone clause its name.
    fn define_lone_ensures(
        &mut self,
        stated: &mut Stated,
        future: TraitImplRef<'a>,
    ) -> Result<(), Error> {
        let written = self.written;
        let clauses = plain_clauses(written.syntax, "ensures");
        let [only] = clauses.as_slice() else {
            return Ok(());
        };
        if only.name().is_some() {
            return Ok(());
        }

        let generics = self.terms.bind(Selection::Plain, 0)?;
        let binders = self.parameter_binders(generics, false)?;
        let names = self.names_for_future(&binders)?;
        let result = Named::new().with("result", self.output_type(future)?);
        let body = result.lambdas(names.into_lets(written.snippet(only.text())));
        written.define(
            stated,
            self.library,
            "awaited",
            binders,
            result.into_pis(Term::UniverseOfBody),
            body,
        );
        Ok(())
    }

    /// `Promises`, and `Cancels` too if the future has a drop.
    fn define_async_ensures(
        &mut self,
        stated: &mut Stated,
        future: TraitImplRef<'a>,
        drop: Option<TraitImplRef<'a>>,
    ) -> Result<(), Error> {
        let before = self
            .terms
            .bind(Selection::Plain, 0)?
            .with("these-ghosts", logic("Trivial"))
            .with("this-call", logic("ThisCall"));
        let first = before.len();
        let binders = self.parameter_binders(before, true)?;
        let last = binders.len().saturating_sub(1);

        let ready = self.poll_variant(future, "make-Ready")?;
        let mut claims = Named::new().with(
            "promises",
            self.about_clauses("Promises", future, first, last)?
                .apply(ready)
                .apply(Term::Local(last)),
        );
        if let Some(drop) = drop {
            let members = self.members_of(drop, &DROP_MEMBERS)?;
            claims.push(
                "cancels",
                self.about_clauses("Cancels", future, first, last)?
                    .apply(members)
                    .apply(Term::Local(last)),
            );
        }

        let claim = Term::RecordType(Box::new(claims.into_fields()));
        self.written.define(
            stated,
            self.library,
            "ensures",
            binders,
            Term::UniverseAboveLevel(0),
            claim,
        );
        Ok(())
    }

    /// `head Pending members clauses`, where the parameters are the variables `first..end`.
    fn about_clauses(
        &mut self,
        head: &str,
        future: TraitImplRef<'a>,
        first: usize,
        end: usize,
    ) -> Result<Term, Error> {
        let mut clauses = self.terms.cite(
            self.library,
            self.written.item,
            "clauses",
            &self.terms.scope.own(),
            Selection::Plain,
        )?;
        for parameter in first..end {
            clauses = clauses.apply(Term::Local(parameter));
        }
        Ok(
            promises(head)
                .apply(self.poll_variant(future, "make-Pending")?)
                .apply(self.members_of(future, &FUTURE_MEMBERS)?)
                .apply(clauses),
        )
    }

    /// A record of some of an impl's members.
    fn members_of(
        &mut self,
        implementation: TraitImplRef<'a>,
        names: &[&str],
    ) -> Result<Term, Error> {
        let witness = self.own_witness(implementation);
        let mut members = Named::new();
        for name in names {
            members.push(*name, Term::project(self.terms.members(&witness)?, *name));
        }
        Ok(members.into_record())
    }

    fn poll_variant(&mut self, future: TraitImplRef<'a>, maker: &str) -> Result<Term, Error> {
        let poll = self.terms.scope.lang_item(LangItem::Poll)?;
        Ok(
            Library::Contracts
                .cite(poll, maker)
                .apply(self.output_type(future)?),
        )
    }

    fn output_type(&mut self, future: TraitImplRef<'a>) -> Result<Term, Error> {
        let witness = self.own_witness(future);
        let output = self.terms.scope.part(&witness, OUTPUT)?;
        self.terms.value_type(&output)
    }

    /// A future's impls have its function's generics.
    fn own_witness(&mut self, implementation: TraitImplRef<'a>) -> Value<'a> {
        let own = self.terms.scope.own();
        self.terms.scope.witness_of(implementation, own)
    }
}

fn promises(name: &str) -> Term {
    Term::global(&ItemPath::root("RattleDescriptions").child("Futures"), name)
}
