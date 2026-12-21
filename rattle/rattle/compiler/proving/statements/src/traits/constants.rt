// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's constants. Each is a member, and a bound says that its table holds that value.

use super::Member;
use crate::callable::Constraint;
use crate::names::{Library, Named, logic};
use crate::scope::{Region, Value};
use crate::stating::{Stated, Written};
use crate::summary::Wording;
use crate::terms::{Selection, Terms};
use crate::{Error, Feature, Summaries, Summary};
use antt::Term;
use base::ItemId;
use quote::{quote_id, quote_index};
use types::{ConstantIn, ConstantRef, Head, ImplRef, ItemRef, KindRef, Owner, TypeRef};

const UNSUPPORTED: Error = Error::Unsupported(Feature::TraitConstant);

/// A trait's constants, and then its ghost members.
pub(super) fn declared_members<'a>(
    item: ItemRef<'a>,
    written: Option<syntax::Item<'a>>,
) -> Vec<Member<'a>> {
    let mut all = Vec::new();
    if let KindRef::Trait(of) = item.kind() {
        for it in of.constants() {
            all.push(Member {
                name: it.item.name(),
                ty: None,
                value: None,
            });
        }
    }
    all.append(&mut super::ghost_members(written));
    all
}

pub(super) fn named<'a>(of: ItemRef<'a>, name: &str) -> Option<ConstantRef<'a>> {
    let found = of.items().find(of.id().child(name))?;
    if found.name() == name {
        found.as_trait_constant()
    } else {
        None
    }
}

/// Under the trait's own binders.
pub(super) fn member_type<'a>(of: ItemRef<'a>, it: ConstantRef<'a>) -> Result<Term, Error> {
    let mut terms = Terms::new(of)?;
    let own = terms.scope.own();
    let ty = terms.scope.evaluate(it.ty, &own)?;
    terms.value_type(&ty)
}

pub(super) fn member_value<'a>(
    terms: &mut Terms<'a>,
    implementation: ImplRef<'a>,
    declared: ConstantRef<'a>,
) -> Result<Term, Error> {
    let own = terms.scope.own();
    match implementation.constant(declared).ok_or(UNSUPPORTED)? {
        ConstantIn::Static(item) => held_value(item),
        ConstantIn::Parameter(parameter) => {
            let number = terms.scope.evaluate(parameter, &own)?;
            terms.constant(&number)
        }
        ConstantIn::Table(parameter, other) => {
            let witness = terms.scope.evaluate(parameter, &own)?;
            Ok(Term::project(terms.members(&witness)?, other.item.name()))
        }
    }
}

/// The prover defines this part of each constant that a static holds.
pub const MODEL: &str = "constant-model";

fn held_value(item: ItemRef<'_>) -> Result<Term, Error> {
    Ok(
        logic("constant_value")
            .apply(closed_source(item)?)
            .apply(Library::Contracts.cite(item.path(), MODEL)),
    )
}

/// `λ D. source`, with every lifetime `'static`. It has no free variables.
fn closed_source(item: ItemRef<'_>) -> Result<Term, Error> {
    if has_parameter(item.constant_type().ok_or(UNSUPPORTED)?) {
        return Err(UNSUPPORTED);
    }
    Ok(Library::Contracts.cite(item.path(), "constant-source"))
}

fn has_parameter(ty: TypeRef<'_>) -> bool {
    let mut pending = vec![ty];
    while let Some(part) = pending.pop() {
        if let Head::Parameter(_) = part.head() {
            return true;
        }
        for child in part.children() {
            pending.push(child);
        }
    }
    false
}

/// States what a table's static holds. If `is_proved`, its crate's theorem shows that.
pub fn state_held(
    item: ItemRef<'_>,
    is_proved: bool,
    summaries: &mut Summaries,
    stated: &mut Stated,
) -> Result<(), Error> {
    let (source, mut terms) = (closed_source(item)?, Terms::new(item)?);
    let mut own = terms.scope.own();
    own.regions = vec![Region::Static; own.regions.len()];
    let ty = terms
        .scope
        .evaluate(item.constant_type().ok_or(UNSUPPORTED)?, &own)?;

    // The declarations are variable 0.
    terms.bind(Selection::All, 1)?;
    let mut chosen = Named::new();
    for slot in terms.scope.slots() {
        // The type cites none of these.
        chosen.push(&slot.name, logic("unseen_lifetime"));
    }
    let body = Term::lambda("this-declarations", chosen.into_lets(terms.source(&ty)?));
    let holding = logic("holding_value")
        .apply(source.apply(Term::Local(0)))
        .apply(held_value(item)?);

    let written = Written::unwritten(summaries, item);
    for (part, ty, value) in [
        ("constant-source", "ConstantSource", body),
        (
            "constant-held",
            "HeldConstant",
            Term::lambda("this-declarations", holding),
        ),
    ] {
        written.define(
            stated,
            Library::Contracts,
            part,
            Named::new(),
            logic(ty),
            value,
        );
    }

    if is_proved
        && let Some(owner) = owner_of(item)
    {
        let mut summary = match summaries.find(owner) {
            Some(it) => it.clone(),
            None => Summary::of_trait(Vec::new()),
        };
        summary.wordings.push(Wording::unparsed(HOLDS, item.name()));
        summaries.insert(owner, summary);
    }
    Ok(())
}

/// An impl's or a trait's summary has this wording for each constant whose static is proved.
const HOLDS: &str = "constant-held";

fn owner_of(constant: ItemRef<'_>) -> Option<ItemId> {
    match constant.get().constant()?.0 {
        Owner::Trait(id, _) | Owner::Impl(id) => Some(id),
        Owner::Module | Owner::Final(_) => None,
    }
}

/// The logic's `Holding` for any declarations, if the constant's crate proves that its static has it.
pub fn cite_held(summaries: &Summaries, constant: ItemRef<'_>) -> Option<Term> {
    for it in summaries.find(owner_of(constant)?)?.wordings.as_slice() {
        if it.part.as_str() == HOLDS && it.text.as_str() == constant.name() {
            return Some(Library::Contracts.cite(constant.path(), HOLDS));
        }
    }
    None
}

impl<'a> Terms<'a> {
    /// The function that reads a trait's constant asks only for that.
    pub(crate) fn read_constant(&self) -> Option<(Value<'a>, ConstantRef<'a>)> {
        let it = self.item.as_trait_constant()?;
        Some((self.scope.own().values.last()?.clone(), it))
    }

    pub(crate) fn reader_constraints(&self) -> Option<Vec<Constraint<'a>>> {
        let (witness, it) = self.read_constant()?;
        Some(vec![Constraint::Constant(witness, it)])
    }

    pub(crate) fn constant_constraint(
        &mut self,
        witness: &Value<'a>,
        it: ConstantRef<'a>,
        depth: usize,
    ) -> Result<Term, Error> {
        let (of, at) = self.scope.bound_of(witness)?;
        let ty = self.scope.evaluate(it.ty, &at)?;

        self.regions = (depth, 0);
        let source = Term::let_in("_", logic("no_regions"), self.source(&ty)?);
        let value = Term::project(self.members(witness)?, it.item.name());
        Ok(
            logic("constant_is")
                .apply(self.concrete(witness)?)
                .apply(quote_id(of.id()))
                .apply(quote_index(it.index))
                .apply(logic("holding_value").apply(source).apply(value)),
        )
    }
}
