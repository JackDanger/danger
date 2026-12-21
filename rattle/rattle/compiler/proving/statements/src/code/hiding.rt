// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `dyn` promises of its hidden type, as the logic's `Generics/Hiding` has it.

use super::filling::Filling;
use super::groups::method_in_group;
use super::{Bound, is_left_open, open_types_of};
use crate::names::{Library, Named, list, logic, quote_bool, quote_id, quote_index};
use crate::scope::{Arguments, Level, Value};
use crate::terms::{Selection, Terms};
use crate::writing::{After, Draft, Wanted, draft, draft_list, value_type};
use crate::{Error, Feature};
use antt::Term;
use base::checked;
use types::{
    Bundle, FunctionRef, GhostMembers, Group, HiddenBound, Hiding, LangItem, Listing, Part,
    PartRef, Route, Subject,
};

/// One constraint of one of the hidden type's bounds.
#[derive(Clone, Copy)]
pub enum Promise<'a> {
    /// `Self` or an associated type, by its index among the parts.
    Type(usize),
    /// A part's index, and its witness's number.
    Supertrait(usize, usize),
    Method(usize, FunctionRef<'a>),
}

/// A `dyn`'s name has these for each bound in turn.
pub fn promises_of<'a>(hiding: &Hiding<'a>, bound: HiddenBound<'a>) -> Vec<Promise<'a>> {
    let mut promises = Vec::new();
    for (index, part) in bound.of.get().parts().iter().enumerate() {
        if matches!(part, Part::Type(_)) {
            promises.push(Promise::Type(index));
        } else if let Some(inner) = hiding.supertrait(bound.witness, index) {
            promises.push(Promise::Supertrait(index, inner));
        }
    }

    let methods = bound.of.methods();
    for (index, &method) in methods.iter().enumerate() {
        if method.is_stated_by_a_dyn() {
            promises.push(Promise::Method(index, method));
        }
    }
    promises
}

fn awaited(hiding: &Hiding<'_>) -> Term {
    let mut all = Vec::new();
    for future in &hiding.futures() {
        let mut fields = Named::new();
        for (name, value) in future.numbers() {
            fields.push(name, Term::Number(value));
        }
        all.push(fields.into_record());
    }
    list(all)
}

fn is_unconditional(listed: &[Value<'_>]) -> bool {
    listed.iter().any(
        |it| matches!(it.as_bound(), Some((of, _)) if of.item().lang() == Some(LangItem::Unconditional)),
    )
}

impl<'a> Terms<'a> {
    /// The name that follows a `dyn`'s methods.
    pub fn hiding(&mut self, ty: &Value<'a>) -> Result<Term, Error> {
        self.write(self.draft_hiding(ty))
    }

    pub(super) fn draft_hiding(&self, ty: &Value<'a>) -> Draft<'a> {
        let at = ty.arguments();
        let Some(hiding) = hiding_of(&at.values) else {
            return draft(bundle_name(&at.values));
        };

        let mut promises = Vec::new();
        for &hidden in &hiding.bounds {
            let written = written_bound(at.values.as_slice(), hidden.route);
            let bound = match self.hidden_bound(&hiding, &at.values, hidden) {
                Ok(bound) => bound,
                Err(error) => {
                    promises.push(Draft::Written(Err(error)));
                    break;
                }
            };
            let subject = match self.subject_of(&hiding, &at.values, hidden.subject) {
                Ok(subject) => subject,
                Err(error) => {
                    promises.push(Draft::Written(Err(error)));
                    break;
                }
            };
            let chooser = written.filter(|_| !is_unconditional(&at.values));

            for &promise in &promises_of(&hiding, hidden) {
                promises.push(self.draft_promise(
                    hidden,
                    &bound,
                    subject.as_ref(),
                    chooser,
                    promise,
                ));
            }
        }
        draft(logic("hiding_name"))
            .apply(quote_id(hiding.table_trait))
            .apply(number(hiding.bundled))
            .apply(draft(logic("awaiting_all").apply(awaited(&hiding))).apply(draft_list(promises)))
    }

    /// Those of one of the hidden type's bounds.
    pub(crate) fn draft_promised_members(
        &self,
        ty: &Value<'a>,
        hidden: HiddenBound<'a>,
    ) -> Result<Draft<'a>, Error> {
        let at = ty.arguments();
        let hiding = hiding_of(&at.values).ok_or(Error::Unsupported(Feature::Dyn))?;
        let written = written_bound(at.values.as_slice(), hidden.route);
        let bound = self.hidden_bound(&hiding, &at.values, hidden)?;
        if let Some(written) = written
            && let Some(chosen) = self.chosen_members(written, is_unconditional(&at.values))
        {
            let partial = Library::Contracts.cite(bound.of.item().path(), "dyn_partial");
            return Ok(
                draft(crate::at_levels(partial, &bound.arguments.levels))
                    .apply_all(plain_types(&bound))
                    .apply(chosen),
            );
        }
        self.draft_hidden_members(&bound, None)
            .ok_or(Error::Unsupported(Feature::Dyn))
    }

    fn hidden_bound(
        &self,
        hiding: &Hiding<'a>,
        listed: &[Value<'a>],
        hidden: HiddenBound<'a>,
    ) -> Result<Bound<'a>, Error> {
        match written_bound(listed, hidden.route) {
            Some(bound) => self.parts_of_bound(bound),
            None => Ok(Bound {
                of: hidden.of,
                binds: 0,
                arguments: Arguments {
                    levels: levels_of(hiding, listed, hidden),
                    ..Arguments::none()
                },
                fixed: Vec::new(),
                inherited: Vec::new(),
                related: Vec::new(),
            }),
        }
    }

    /// Any but the hidden type.
    fn subject_of(
        &self,
        hiding: &Hiding<'a>,
        listed: &[Value<'a>],
        subject: Subject,
    ) -> Result<Option<Value<'a>>, Error> {
        for &owner in &hiding.bounds {
            if subject.owner() == Some(owner.witness) {
                let types = types_of(&self.hidden_bound(hiding, listed, owner)?);
                return match types.get(subject.position_in(owner.of)) {
                    Some(ty) => Ok(Some(ty.clone())),
                    None => Err(Error::Unsupported(Feature::Dyn)),
                };
            }
        }
        Ok(None)
    }

    fn draft_promise(
        &self,
        hidden: HiddenBound<'a>,
        bound: &Bound<'a>,
        subject: Option<&Value<'a>>,
        chooser: Option<&Value<'a>>,
        promise: Promise<'a>,
    ) -> Draft<'a> {
        let witness = number(hidden.witness);
        match promise {
            Promise::Type(index) => draft(logic("type_promise"))
                .apply(witness)
                .apply(number(index))
                .apply(part_source(hidden, bound, subject, index).lambda("κ")),
            Promise::Supertrait(index, inner) => draft(
                logic("supertrait_promise")
                    .apply(witness)
                    .apply(number(index))
                    .apply(number(inner)),
            ),
            Promise::Method(index, method) => {
                let whole = match &Group::of(bound.of) {
                    Some(group) => self.draft_promise_in_group(group, bound, (index, method)),
                    None => self.draft_promised_prototype(hidden, bound, subject, chooser, method),
                };

                draft(logic("method_promise")).apply(
                    draft(logic("dyn_method"))
                        .apply(witness)
                        .apply(quote_id(hidden.of.id()))
                        .apply(number(index))
                        .apply(quote_index(bound.binds))
                        .apply(self.with_implied(bound, whole).lambda("κ")),
                )
            }
        }
    }

    fn draft_promised_prototype(
        &self,
        hidden: HiddenBound<'a>,
        bound: &Bound<'a>,
        subject: Option<&Value<'a>>,
        chooser: Option<&Value<'a>>,
        method: FunctionRef<'a>,
    ) -> Draft<'a> {
        let contract = Library::Contracts.cite(method.item().path(), "dyn_at");
        let contract = crate::at_levels(contract, &bound.arguments.levels).apply(Term::Local(
            self.declarations,
        ));
        match self.draft_hidden_members(bound, chooser) {
            Some(members) => draft(contract)
                .apply_all(quoted_sources(hidden, bound))
                .apply(members)
                .apply(self_source(hidden, subject)),
            None => draft(logic("uncallable")),
        }
    }

    fn draft_promise_in_group(
        &self,
        group: &Group<'a>,
        bound: &Bound<'a>,
        (index, method): (usize, FunctionRef<'a>),
    ) -> Draft<'a> {
        match Filling::at_bound(bound, Selection::All) {
            Ok(filling) => {
                let whole = self.draft_group(group, &filling, &bound.arguments.levels);
                method_in_group(true, whole, group.position, method, checked::to_u32(index))
            }
            Err(error) => Draft::Written(Err(error)),
        }
    }

    fn draft_hidden_members(
        &self,
        bound: &Bound<'a>,
        chooser: Option<&Value<'a>>,
    ) -> Option<Draft<'a>> {
        if let Some(written) = chooser
            && let Some(chosen) = self.choice_for(written)
        {
            return Some(draft(chosen));
        }
        if bound.of.ghosts() == GhostMembers::SomeLackDefaults {
            return None;
        }
        let defaults = Library::Contracts.cite(bound.of.item().path(), "dyn_members");
        let defaults = crate::at_levels(defaults, &bound.arguments.levels);
        Some(draft(defaults).apply_all(plain_types(bound)))
    }
}

/// All that a `dyn` promises if it can't be opened.
fn bundle_name(listed: &[Value<'_>]) -> Term {
    let mut traits = Vec::new();
    for bound in listed {
        if let Some((of, _)) = bound.as_bound() {
            traits.push(of);
        }
    }
    match Bundle::of(&traits) {
        Some(it) => logic("bundle_name")
            .apply(quote_id(it.table_trait))
            .apply(number(it.count)),
        None => logic("no_name"),
    }
}

pub(crate) fn hiding_of<'a>(listed: &[Value<'a>]) -> Option<Hiding<'a>> {
    let (mut traits, mut has_open_type, mut binds_lifetimes) = (Vec::new(), false, false);
    for bound in listed {
        if let Some((of, binds)) = bound.as_bound() {
            traits.push(of);
            has_open_type |= !open_types_of(bound).is_empty();
            binds_lifetimes |= binds > 0;
        }
    }
    Hiding::of(
        &traits,
        Listing {
            has_open_type,
            binds_lifetimes,
        },
    )
}

/// A supertrait has those that its trait gives it, and comes after that.
fn levels_of<'a>(hiding: &Hiding<'a>, listed: &[Value<'a>], wanted: HiddenBound<'a>) -> Vec<Level> {
    let mut found: Vec<(HiddenBound<'a>, Arguments<'a>)> = Vec::new();
    for &bound in &hiding.bounds {
        let mut at = Arguments::none();
        match bound.route {
            Route::Listed(position) => {
                if let Some(written) = listed.get(position) {
                    at.levels = written.levels().to_vec();
                }
            }
            Route::Supertrait { witness, index } => {
                for (outer, given) in &found {
                    if outer.witness == witness
                        && let Some(PartRef::Witness(it)) = outer.of.parts().get(index)
                    {
                        at.levels = given.levels_of(it.ty);
                    }
                }
            }
        }
        if bound.witness == wanted.witness {
            return at.levels;
        }
        found.push((bound, at));
    }
    Vec::new()
}

fn written_bound<'v, 'a>(listed: &'v [Value<'a>], route: Route) -> Option<&'v Value<'a>> {
    match route {
        Route::Listed(position) => listed.get(position),
        Route::Supertrait { .. } => None,
    }
}

/// Its arguments after `Self`, which are all types, and then its associated types.
fn types_of<'a>(bound: &Bound<'a>) -> Vec<Value<'a>> {
    let mut types = Vec::new();
    for argument in bound.arguments.values.iter().skip(1) {
        types.push(argument.clone());
    }
    for (_, ty) in &bound.fixed {
        types.push(ty.clone());
    }
    types
}

fn plain_types<'a>(bound: &Bound<'a>) -> Vec<Draft<'a>> {
    let mut all = Vec::new();
    for ty in &types_of(bound) {
        all.push(if is_left_open(ty) {
            draft(logic("DynValue"))
        } else {
            value_type(ty)
        });
    }
    all
}

/// One for each of the bound's types, and none for `Self`.
fn quoted_sources<'a>(hidden: HiddenBound<'a>, bound: &Bound<'a>) -> Vec<Draft<'a>> {
    let mut all = Vec::new();
    for argument in bound.arguments.values.iter().skip(1) {
        all.push(quoted_source(argument));
    }
    for (index, ty) in &bound.fixed {
        all.push(associated_source(hidden, *index, ty));
    }
    all
}

fn quoted_source<'a>(ty: &Value<'a>) -> Draft<'a> {
    draft(logic("quoted_source")).apply(Draft::Wanted(Wanted::SourceUnderRegions(ty.clone())))
}

fn associated_source<'a>(hidden: HiddenBound<'a>, index: u32, ty: &Value<'a>) -> Draft<'a> {
    if is_left_open(ty) {
        draft(open_source(hidden.witness, index, hidden.is_seen))
    } else {
        quoted_source(ty)
    }
}

/// `Self` is the first part, and fails if any of the bound's types can't be stated.
fn part_source<'a>(
    hidden: HiddenBound<'a>,
    bound: &Bound<'a>,
    subject: Option<&Value<'a>>,
    index: usize,
) -> Draft<'a> {
    for (part, ty) in &bound.fixed {
        if *part as usize == index {
            return associated_source(hidden, *part, ty);
        }
    }
    match subject {
        Some(ty) => subject_source(hidden.subject, ty),
        None => draft_list(quoted_sources(hidden, bound)).then(After::Hidden {
            is_seen: hidden.is_seen,
        }),
    }
}

fn subject_source<'a>(subject: Subject, ty: &Value<'a>) -> Draft<'a> {
    match subject {
        Subject::Associated { witness, index } if is_left_open(ty) => draft(open_source(
            witness, index, false,
        )),
        _ => quoted_source(ty),
    }
}

/// A bound on a type that the `dyn` gives sees nothing of its values.
fn self_source<'a>(hidden: HiddenBound<'a>, subject: Option<&Value<'a>>) -> Draft<'a> {
    match subject {
        Some(ty) => draft(logic("self_of_part"))
            .apply(subject_source(hidden.subject, ty))
            .apply(quote_bool(hidden.is_seen && is_left_open(ty))),
        None => draft(logic("self_in_promises").apply(quote_bool(hidden.is_seen))),
    }
}

pub(super) fn open_source(witness: usize, index: u32, is_seen: bool) -> Term {
    logic("open_source")
        .apply(number(witness))
        .apply(quote_index(index))
        .apply(quote_bool(is_seen))
}

pub(crate) fn hidden_source(is_seen: bool, tag: Term) -> Term {
    logic("hidden_source").apply(quote_bool(is_seen)).apply(tag)
}

fn number(value: usize) -> Term {
    Term::Number(value as u64)
}
