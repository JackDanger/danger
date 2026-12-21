// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a derived drop says of its fields. The drop is proved to meet each claim, but would also meet a
//! weaker one. So a clause that cites one trusts this.

use super::{FieldAt, as_drop, fields_of};
use crate::data::derived::cycles::may_cite;
use crate::data::derived::{constructors, deriving_module, find_impl};
use crate::data::values::field_name;
use crate::names::{Library, Named, list, logic};
use crate::scope::{Form, Sort, Value};
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use crate::{Error, Feature, Level, Summaries, quote_level};
use antt::Term;
use base::Name;
use types::{DataRef, Field, LangItem, TraitImplRef, TypeRef};

#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
enum Claim {
    Shows,
    Ends,
    Panics,
}

/// Defines `drop-shows`, and `drop-fields_end` and `drop-fields_panic`, if the drop has them.
pub(crate) fn define_by_fields(written: &Written<'_>, stated: &mut Stated) -> Result<(), Error> {
    let Some(drop) = as_drop(written.item) else {
        return Ok(());
    };
    let by_fields = written.summaries.by_fields(written.item.id());
    if !by_fields.shown.is_empty() {
        define(written, drop, Claim::Shows, &by_fields.shown, stated)?;
        let second = written.item.id().child("drops_nothing");
        if written.item.items().get().asks_its_fields(second) {
            define_of_all(written, drop, &by_fields.shown, stated)?;
        }
    }
    if !by_fields.counted.is_empty() {
        define(written, drop, Claim::Ends, &by_fields.counted, stated)?;
        define(written, drop, Claim::Panics, &by_fields.counted, stated)?;
    }
    Ok(())
}

/// Whether there are such fields, and each one's impl can be found and cited.
pub(super) fn can_state<'a>(
    it: TraitImplRef<'a>,
    ty: DataRef<'a>,
    listed: &[FieldAt],
    summaries: &mut Summaries,
) -> bool {
    !listed.is_empty()
        && !has_family_members(it, summaries)
        && summaries
            .unless_failed(it.implementation.id(), cite_each(it, ty, listed))
            .is_some()
}

fn cite_each<'a>(it: TraitImplRef<'a>, ty: DataRef<'a>, listed: &[FieldAt]) -> Result<(), Error> {
    let mut terms = Terms::new(it.implementation.item())?;
    let whole = own_type(&mut terms, it)?;
    for &(at, field) in &fields_of(ty) {
        if listed.contains(&at) {
            members_of(&mut terms, it, &whole, field)?;
        }
    }
    Ok(())
}

/// An impl's description has no members for a bound on a `type Of<T>`, so it can't cite what takes those.
fn has_family_members(it: TraitImplRef<'_>, summaries: &mut Summaries) -> bool {
    let item = it.implementation.item();
    match &summaries.unless_failed(item.id(), Terms::new(item)) {
        Some(terms) => !terms.scope.slots_of(Sort::FamilyMembers).is_empty(),
        None => true,
    }
}

/// A field that a bound makes `Copy` is never dropped, so nothing shows its `dropped`.
pub(super) fn may_skip_a_drop(it: TraitImplRef<'_>, summaries: &mut Summaries) -> bool {
    let item = it.implementation.item();
    let Some(terms) = &summaries.unless_failed(item.id(), Terms::new(item)) else {
        return true;
    };
    for witness in &terms.scope.assumed() {
        if matches!(witness.form(), Form::Assumed(of) if of.item().lang() == Some(LangItem::Copy)) {
            return true;
        }
    }
    false
}

fn define<'a>(
    written: &Written<'a>,
    (it, ty): (TraitImplRef<'a>, DataRef<'a>),
    claim: Claim,
    listed: &[FieldAt],
    stated: &mut Stated,
) -> Result<(), Error> {
    let mut terms = Terms::new(written.item)?;
    let whole = own_type(&mut terms, it)?;

    let (mut cases, mut of_struct) = (Named::new(), None);
    for (position, (variant, fields)) in ty.variants_with_fields().iter().enumerate() {
        let mut each = Vec::new();
        for (index, (field, field_type)) in fields.iter().enumerate() {
            if listed.contains(&(position, index)) {
                let members = members_of(&mut terms, it, &whole, *field_type)?;
                each.push(claim.of_field(members, value_of(ty, *field)));
            }
        }

        let mut all = claim.of_all(each);
        if ty.get().is_enum() {
            for field in variant.fields().iter().rev() {
                all = Term::lambda(&binder_for(field), all);
            }
            cases.push(variant.name(), all);
        } else {
            of_struct = Some(Term::lambda("this-value", all));
        }
    }

    let mut body = match of_struct {
        Some(body) => body,
        None => Term::Cases(constructors(ty), Box::new(cases.into_fields())),
    };
    let values = terms.value_type(&whole)?;
    let sort = if claim == Claim::Shows {
        let level = Level::own(it.bound.ty.level(0));
        Term::pi("_", values, Term::UniverseAt(quote_level(&level)))
    } else {
        body = Term::lambda("this-call", body);
        let of_value = Term::pi("_", values, Term::UniverseAboveLevel(0));
        Term::pi("_", logic("ThisCall"), of_value)
    };

    let binders = terms.bind(Selection::Plain, 0)?;
    written.define(
        stated,
        Library::Contracts,
        claim.part(),
        binders,
        sort,
        body,
    );
    Ok(())
}

/// Defines `drops_nothing-shows`: if each of these fields shows its claim at any value, so does the type.
fn define_of_all<'a>(
    written: &Written<'a>,
    (it, ty): (TraitImplRef<'a>, DataRef<'a>),
    listed: &[FieldAt],
    stated: &mut Stated,
) -> Result<(), Error> {
    let mut terms = Terms::new(written.item)?;
    let whole = own_type(&mut terms, it)?;
    let lemmas = deriving_module(it.bound.of).child("Drops");

    let (mut cases, mut of_struct, mut premises) = (Named::new(), None, Named::new());
    for (position, (variant, fields)) in ty.variants_with_fields().iter().enumerate() {
        let mut each = Vec::new();
        for (index, (field, field_type)) in fields.iter().enumerate() {
            if listed.contains(&(position, index)) {
                let name = format!("this-premise-{position}-{index}");
                premises.push(&name, at_any_value(&mut terms, it, &whole, *field_type)?);
                each.push(Term::Variable(Name::new(&name)).apply(value_of(ty, *field)));
            }
        }

        let mut all = each.pop().unwrap_or(Term::global(&lemmas, "nothing"));
        while let Some(earlier) = each.pop() {
            all = Term::pair(earlier, all);
        }
        if ty.get().is_enum() {
            for field in variant.fields().iter().rev() {
                all = Term::lambda(&binder_for(field), all);
            }
            cases.push(variant.name(), all);
        } else {
            of_struct = Some(Term::lambda("this-value", all));
        }
    }

    let body = premises.lambdas(match of_struct {
        Some(body) => body,
        None => Term::Cases(constructors(ty), Box::new(cases.into_fields())),
    });
    let own = terms.scope.own();
    let shows = terms.cite(
        Library::Contracts,
        written.item,
        Claim::Shows.part(),
        &own,
        Selection::Plain,
    )?;
    let claim = for_any_value(terms.value_type(&whole)?, shows);

    let binders = terms.bind(Selection::Plain, 0)?;
    written.define(
        stated,
        Library::Contracts,
        "drops_nothing-shows",
        binders,
        premises.into_pis(claim),
        body,
    );
    Ok(())
}

fn at_any_value<'a>(
    terms: &mut Terms<'a>,
    it: TraitImplRef<'a>,
    whole: &Value<'a>,
    field: TypeRef<'a>,
) -> Result<Term, Error> {
    let value = terms.scope.evaluate(field, &whole.arguments())?;
    let dropped = Term::project(members_of(terms, it, whole, field)?, "dropped");
    Ok(for_any_value(terms.value_type(&value)?, dropped))
}

fn for_any_value(values: Term, claim: Term) -> Term {
    let this_value = Term::Variable(Name::new("this-value"));
    Term::pi("this-value", values, claim.apply(this_value))
}

impl Claim {
    fn part(self) -> &'static str {
        match self {
            Claim::Shows => "drop-shows",
            Claim::Ends => "drop-fields_end",
            Claim::Panics => "drop-fields_panic",
        }
    }

    fn of_field(self, members: Term, value: Term) -> Term {
        let this_call = Term::Variable(Name::new("this-call"));
        match self {
            Claim::Shows => Term::project(members, "dropped").apply(value),
            Claim::Ends => Term::project(members, "drop-total_if")
                .apply(this_call)
                .apply(value),
            Claim::Panics => Term::project(members, "drop-allows")
                .apply(this_call)
                .apply(value)
                .apply(logic("panic")),
        }
    }

    fn of_all(self, mut each: Vec<Term>) -> Term {
        match self {
            Claim::Ends => logic("AllOf").apply(list(each)),
            Claim::Panics => logic("AnyOf").apply(list(each)),
            Claim::Shows => {
                let mut all = each.pop().unwrap_or(logic("NothingShown"));
                while let Some(earlier) = each.pop() {
                    all = logic("BothShown").apply(earlier).apply(all);
                }
                all
            }
        }
    }
}

fn own_type<'a>(terms: &mut Terms<'a>, it: TraitImplRef<'a>) -> Result<Value<'a>, Error> {
    let own = terms.scope.own();
    terms.scope.evaluate(it.bound.subject, &own)
}

fn members_of<'a>(
    terms: &mut Terms<'a>,
    it: TraitImplRef<'a>,
    whole: &Value<'a>,
    field: TypeRef<'a>,
) -> Result<Term, Error> {
    let value = terms.scope.evaluate(field, &whole.arguments())?;
    let witness = find_impl(&mut terms.scope, it.bound.of, &value)?;
    if let Some(ty) = whole.as_data()
        && may_cite(&mut terms.scope, &witness, ty)?
    {
        return Err(Error::Unsupported(Feature::DeriveOnField));
    }
    terms.members(&witness)
}

fn value_of(ty: DataRef<'_>, field: &Field) -> Term {
    if ty.get().is_enum() {
        return Term::Variable(Name::new(&binder_for(field)));
    }
    Term::project(Term::Variable(Name::new("this-value")), &field_name(field))
}

fn binder_for(field: &Field) -> String {
    format!("this-field-{}", field.position())
}
