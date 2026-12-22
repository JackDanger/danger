// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `facts` of an `impl Owns` or an `impl Model`: what holds of every value, given each parameter's `T-facts`.
//!
//! No contract cites them. The type's crate proves `X-facts-law`, and other proofs assume it as `X-facts-use`.

use crate::data::{Data, Meaning, described_type, member};
use crate::names::{Library, Named, list, logic, part_name};
use crate::scope::{Slot, Sort};
use crate::stating::{Law, LawKind, Stated};
use crate::terms::Selection;
use crate::traits::ghost_members;
use crate::{Error, Feature, Flaw, Summaries, Summary};
use antt::Term;
use base::Name;
use types::{DataRef, ItemRef, KindRef};

const FACTS: &str = "facts";

/// An impl has one if it gives a type its facts.
pub(crate) fn summarize(item: ItemRef<'_>, written: syntax::Item<'_>) -> Option<Summary> {
    let KindRef::Impl(it) = item.kind() else {
        return None;
    };
    if described_type(it).is_none() || !lists_facts(Some(written)) {
        return None;
    }

    let mut summary = Summary::of_trait(Vec::new());
    summary.written.push(Name::new(FACTS));
    Some(summary)
}

/// The type that this item gives its facts.
pub fn type_with_facts<'a>(summaries: &Summaries, item: ItemRef<'a>) -> Option<DataRef<'a>> {
    let KindRef::Impl(it) = item.kind() else {
        return None;
    };
    let written = &summaries.find(item.id())?.written;
    if written.iter().any(|name| name.as_str() == FACTS) {
        described_type(it)
    } else {
        None
    }
}

pub(super) fn lists_facts(written: Option<syntax::Item<'_>>) -> bool {
    ghost_members(written).iter().any(|it| it.name == FACTS)
}

fn with_facts(source: Term, holds: Term) -> Term {
    Named::new()
        .with("source", source)
        .with("Holds", holds)
        .into_record()
}

impl<'w, 'a> Data<'w, 'a> {
    pub(super) fn define_facts(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (Meaning::Owns(description) | Meaning::Model(description)) = self.meaning else {
            return Ok(());
        };
        if !lists_facts(description.syntax) {
            return Ok(());
        }
        if self.has_levels() {
            return Err(Error::Unsupported(Feature::FactsAtLevels));
        }

        self.define_predicate(member(description, FACTS)?, stated)?;
        let law = self.facts_law()?;
        let as_use = logic("facts_use")
            .apply(Term::project(self.own("head"), "id"))
            .apply(self.own("facts-law"));
        self.define_plain("facts-law", logic("FactsLaw"), law, stated);
        self.define_plain("facts-use", logic("Use"), as_use, stated);

        stated.laws.push(Law {
            subject: self.id(),
            name: Name::new(&part_name(self.written.item.path(), FACTS)),
            kind: LawKind::Facts,
            location: description.location(),
        });
        Ok(())
    }

    /// `X-facts T .. target T-facts ..`
    fn define_predicate(&mut self, body: Term, stated: &mut Stated) -> Result<(), Error> {
        let mut binders = self.terms.bind(Selection::Values, 0)?;
        binders.push("target", logic("Target"));

        let mut value = self.own("Value");
        for slot in &self.type_slots() {
            value = value.apply(self.terms.variable(slot));
            bind_facts(&mut binders, slot, self.terms.variable(slot));
        }
        let ty = logic("FactsOf").apply(value);
        self.written
            .define(stated, Library::Contracts, FACTS, binders, ty, body);
        Ok(())
    }

    /// `λ D IsShown. (arguments) (T-facts ..) → IsShown case`
    fn facts_law(&mut self) -> Result<Term, Error> {
        const FIRST: usize = 2;
        let mut binders = self.terms.bind(Selection::Identity, FIRST)?;
        let (mut holds, mut parameters) = (self.facts_at_values(), Vec::new());
        for slot in &self.type_slots() {
            let level = binders.len().saturating_add(FIRST);
            if bind_facts(
                &mut binders,
                slot,
                Term::project(self.terms.variable(slot), "Value"),
            ) {
                holds = holds.apply(Term::Local(level));
                parameters.push(with_facts(self.terms.variable(slot), Term::Local(level)));
            }
        }

        let (mut source, mut lifetimes) = (self.own("source").apply(Term::Local(0)), Vec::new());
        for slot in self.terms.scope.slots() {
            if Selection::Identity.has(slot.sort) {
                source = source.apply(self.terms.variable(slot));
            }
            if slot.sort == Sort::Lifetime {
                lifetimes.push(self.terms.variable(slot));
            }
        }

        let case = Named::new()
            .with("whole", with_facts(source, holds))
            .with("parameters", list(parameters))
            .with("lifetimes", list(lifetimes))
            .then(self.kept_bounds()?);
        let each = binders.into_pis(Term::Local(1).apply(case.into_record()));
        Ok(Term::lambda("the-declarations", Term::lambda("IsShown", each)))
    }

    /// It still takes its parameters' facts.
    fn facts_at_values(&self) -> Term {
        let mut facts = self.own(FACTS);
        for slot in self.terms.scope.slots() {
            if slot.sort == Sort::Type {
                facts = facts.apply(Term::project(self.terms.variable(slot), "Value"));
            } else if Selection::Values.has(slot.sort) {
                facts = facts.apply(self.terms.variable(slot));
            }
        }
        facts.apply(Term::project(Term::Local(0), "target"))
    }

    /// A case's fields about the bounds whose members the type's name keeps.
    fn kept_bounds(&mut self) -> Result<Named, Error> {
        let (mut bounded, mut kept, mut again) = (Vec::new(), Vec::new(), Vec::new());
        for slot in &self.terms.scope.slots_of(Sort::Kept) {
            let own = self.terms.scope.own();
            let witness = self.terms.scope.follow(&slot.path, &own)?;
            let (_, at) = self.terms.scope.bound_of(&witness)?;
            let subject = self.terms.source(
                at.values
                    .first()
                    .ok_or(Error::IllFormed(Flaw::MissingArgument))?,
            )?;
            bounded.push(logic("life_of").apply(Term::project(subject, "name")));

            let members = self.terms.cite_trait(&witness, "kept_in")?;
            let keep = self.terms.cite_trait(&witness, "kept")?;
            kept.push(self.terms.variable(slot));
            again.push(keep.apply(members.apply(self.terms.variable(slot))));
        }
        Ok(
            Named::new()
                .with("bounded", list(bounded))
                .with("kept", list(kept))
                .with("kept_again", list(again)),
        )
    }
}

/// Binds `T-facts`, unless the slot is an associated type's. Returns whether it did.
fn bind_facts(binders: &mut Named, slot: &Slot, values: Term) -> bool {
    if slot.is_inner() {
        return false;
    }
    binders.push(
        &format!("{}-facts", slot.name),
        logic("FactsOf").apply(values),
    );
    true
}
