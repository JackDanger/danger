// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type whose name keeps its invariants, so that a ghost field may cite a bound's members.
//!
//! `X-Bounds` is the record of those members. `X-kept_invariants` takes it, and gives the predicate that the
//! name has. `Logic/Types/Kept.antt` says why.

ghost { from Rattle.statements.specs.Slots use least_path };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::Data;
use crate::names::{Library, Named, apply_all, list, logic};
use crate::scope::implicit::at_levels;
use crate::scope::{Arguments, Form, Scope, Slot, Sort, is_data};
use crate::stating::Stated;
use crate::terms::{Binding, Selection, Terms};
use crate::writing::{Draft, draft, members, source, value_type};
use crate::{Error, Feature};
use antt::Term;
use types::{BoundRef, DataRef, Head, ItemRef, KindRef, ParameterRef, PartRef};

pub(crate) fn keeps_invariants(item: ItemRef<'_>) -> bool {
    matches!(item.kind(), KindRef::Type(it) if it.get().keeps_invariants())
}

/// Whether `X-Bounds` has this bound's members. It holds each associated type as a plain type, so none may
/// take arguments or depend on a `for<'a>`.
pub(crate) fn can_be_kept(bound: BoundRef<'_>) -> bool {
    let mut all = bound.of.implied_bounds();
    all.push(bound);
    for it in all {
        if it.of.get().has_family() || it.has_types_by_lifetimes() {
            return false;
        }
    }
    true
}

/// The fields of `X-Bounds`: the members, and each associated type that the type's values don't take.
pub fn kept_slots(item: ItemRef<'_>) -> Result<Vec<Slot>, Error>
    ensures { IfOk result λ all. All (λ slot. 0 < least_path slot.sort) all }
{
    let (own, mut kept) = (Scope::new(item)?, Vec::new());
    for slot in Scope::with_bounds(item, false)?.slots() {
        if is_kept(&own, slot) {
            kept.push(slot.clone());
        }
    }
    Ok(kept)
}

fn is_kept(own: &Scope<'_>, slot: &Slot) -> bool
    ensures { IsTrue result → 0 < least_path slot.now.sort }
{
    match slot.sort {
        Sort::Members => true,
        Sort::Type => parameter_for(own, slot).is_none(),
        _ => false,
    }
}

/// Its position among the types and constants that the type's values take.
fn parameter_for(own: &Scope<'_>, wanted: &Slot) -> Option<usize> {
    let mut position = 0usize;
    for slot in own.slots() {
        if slot.sort == wanted.sort
            && slot.path == wanted.path
            && Selection::Values.has(slot.sort)
        {
            return Some(position);
        }
        position = position.saturating_add(matches!(slot.sort, Sort::Type | Sort::Const) as usize);
    }
    None
}

/// Whether its invariants would be a part of themselves.
fn keeps_itself(ty: DataRef<'_>) -> bool {
    let (mut seen, mut pending) = (Vec::new(), vec![ty]);
    while let Some(next) = pending.pop() {
        for (inner, _) in next.kept_in_fields() {
            if !seen.contains(&inner.id()) {
                seen.push(inner.id());
                pending.push(inner);
            }
        }
    }
    seen.contains(&ty.id())
}

/// Those in a name, given the variable for its `Fixed`.
pub(super) fn invariants_in(fixed: usize) -> Term {
    logic("predicate_in")
        .apply(Term::Local(fixed))
        .apply(Term::Number(0))
}

pub(super) fn kept_invariant(index: u64, kept: Term) -> Term {
    logic("kept_invariant")
        .apply(Term::Number(index))
        .apply(kept)
}

fn is_generic(at: &Arguments<'_>) -> bool {
    for argument in &at.values {
        let mut all = argument.within();
        while let Some(it) = all.next() {
            if matches!(it.form(), Form::Variable(_) | Form::Assumed(_)) {
                return true;
            }
        }
    }
    false
}

impl<'a> Terms<'a> {
    /// A type's `X-Bounds`.
    pub fn bounds_of_type(&mut self, item: ItemRef<'a>, at: &Arguments<'a>) -> Result<Term, Error> {
        let record = self.draft_bounds(item, at)?;
        self.write(record)
    }

    pub(super) fn draft_bounds(
        &mut self,
        item: ItemRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Draft<'a>, Error> {
        let mut fields = Vec::new();
        for slot in &kept_slots(item)? {
            let value = self.scope.follow(&slot.path, at)?;
            let field = if slot.sort == Sort::Type {
                value_type(&value)
            } else {
                members(&value)
            };
            fields.push((slot.name.clone(), field));
        }
        Ok(Draft::record(fields))
    }

    /// A type's own definitions have no members of its bounds.
    pub(crate) fn lacks_members(&self, at: &Arguments<'a>) -> bool {
        self.scope.has_only_witnesses && is_generic(at)
    }

    pub(super) fn own_invariants(&self) -> Option<Term> {
        Some(self.variable(self.scope.slots_of(Sort::Invariants).first()?))
    }

    /// What the name of this type has.
    pub(crate) fn draft_invariants(
        &mut self,
        item: ItemRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Draft<'a>, Error> {
        if self.lacks_members(at) {
            Ok(draft(self.invariants_of_field(item, at)?))
        } else if is_data(self.item) && !self.scope.has_only_witnesses {
            // `X-kept_invariants` is being defined, and uses no name.
            Ok(draft(logic("no_invariant")))
        } else {
            self.draft_by_members(item, at)
        }
    }

    /// A field has no members, so its type's invariants are a part of its owner's.
    fn invariants_of_field(
        &mut self,
        item: ItemRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Term, Error> {
        let (KindRef::Type(owner), KindRef::Type(inner), Some(kept)) = (
            self.item.kind(),
            item.kind(),
            self.own_invariants(),
        ) else {
            return Err(Error::Unsupported(Feature::KeptInvariants));
        };

        let own = self.scope.own();
        let wanted = self.scope.type_of(inner, at.clone());
        if wanted.is_same_type(&self.scope.type_of(owner, own.clone())) {
            return Ok(kept);
        }

        let mut index = 1u64;
        for (_, ty) in owner.kept_in_fields() {
            if wanted.is_same_type(&self.scope.evaluate(ty, &own)?) {
                return Ok(kept_invariant(index, kept));
            }
            index = index.saturating_add(1);
        }
        Err(Error::Unsupported(Feature::KeptInvariants))
    }

    fn draft_by_members(
        &mut self,
        item: ItemRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Draft<'a>, Error> {
        let cited = Library::Contracts.cite(item, "kept_invariants");
        let mut kept = draft(at_levels(cited, &at.levels).apply(Term::Local(self.declarations)));

        let other = Scope::new(item)?;
        for slot in other.slots() {
            if slot.sort == Sort::Type {
                let ty = self.scope.follow(&slot.path, at)?;
                kept = kept.apply(draft(logic("seen")).apply(source(&ty)));
            } else if slot.sort == Sort::Const {
                let value = self.scope.follow(&slot.path, at)?;
                kept = kept.apply(self.constant(&value));
            }
        }
        Ok(kept.apply(self.draft_bounds(item, at)?))
    }
}

impl<'w, 'a> Data<'w, 'a> {
    /// Whether its ghost fields take `X-Bounds`.
    pub(super) fn takes_members(&self) -> bool {
        self.definition.keeps_invariants() && self.has_ghost_fields()
    }

    /// What a ghost field takes before the real ones.
    pub(super) fn invariant_binders(&mut self) -> Result<Named, Error> {
        if self.takes_members() {
            self.bounds_binders()
        } else {
            self.terms.bind(Selection::Values, 0)
        }
    }

    pub(super) fn bounds_binders(&mut self) -> Result<Named, Error> {
        let binders = self.terms.bind(Selection::Values, 0)?;
        let mut ty = self.own("Bounds");
        for variable in 0..binders.len() {
            ty = ty.apply(Term::Local(variable));
        }
        Ok(binders.with("Self-bounds", ty))
    }

    /// Like `T-Ord`, under `count` of those binders.
    pub(super) fn members_by_name(&self, count: usize) -> Result<Named, Error> {
        if self.takes_members() {
            self.bounds_by_name(count)
        } else {
            Ok(Named::new())
        }
    }

    pub(super) fn bounds_by_name(&self, count: usize) -> Result<Named, Error> {
        let mut names = Named::new();
        for slot in &kept_slots(self.written.item)? {
            let all = Term::Local(count.saturating_sub(1));
            names.push(&slot.name, Term::project(all, &slot.name));
        }
        Ok(names)
    }

    pub(super) fn define_kept(&mut self, stated: &mut Stated) -> Result<(), Error> {
        if !self.definition.keeps_invariants() {
            return Ok(());
        }
        if keeps_itself(self.ty)
            || self
                .ty
                .inner_parts()
                .iter()
                .any(|part| part.lifetime.is_some())
        {
            return Err(Error::Unsupported(Feature::KeptInvariants));
        }

        let item = self.written.item;
        let mut terms = Terms::in_scope(item, Scope::with_bounds(item, false)?)?;
        self.define_bounds(stated, &mut terms)?;

        // The variables are the declarations, each type and constant, and then the bounds.
        let mut binders = Named::new().with("the-declarations", logic("Declarations"));
        for slot in self.terms.scope.slots() {
            match slot.sort {
                Sort::Type => binders.push(&slot.name, logic("Seen")),
                Sort::Const => binders.push(&slot.name, logic("ℕ")),
                _ => {}
            }
        }
        let (bounds, ty) = (binders.len(), self.own("Bounds"));
        binders.push(
            "Self-bounds",
            apply_all(ty, values(&self.terms.scope, true)),
        );

        let (own, mut parts) = (terms.scope.own(), Vec::new());
        terms.binding = Binding::Curried(Selection::All, binders.len());
        for (inner, ty) in self.ty.kept_in_fields() {
            let at = terms.scope.evaluate(ty, &own)?.arguments();
            let part = terms.draft_by_members(inner.item(), &at)?;
            parts.push(terms.write(part)?);
        }

        let all = logic("cons")
            .apply(self.own_invariant(&self.terms.scope, bounds))
            .apply(stand_ins(&self.terms.scope, &terms.scope, bounds).into_lets(list(parts)));
        self.written.define(
            stated,
            Library::Contracts,
            "kept_invariants",
            binders,
            logic("Predicate"),
            logic("kept_invariants").apply(all),
        );
        Ok(())
    }

    fn define_bounds(&self, stated: &mut Stated, terms: &mut Terms<'a>) -> Result<(), Error> {
        let (slots, own) = (terms.scope.slots.clone(), &self.terms.scope);
        let (mut binders, mut fields) = (Named::new(), Named::new());
        for slot in own.slots() {
            match slot.sort {
                Sort::Type => binders.push(&slot.name, Term::Universe(0)),
                Sort::Const => binders.push(&slot.name, logic("ℕ")),
                _ => {}
            }
        }

        // The variable for each earlier slot, which is a parameter or a field.
        let mut earlier = Vec::new();
        for slot in slots.all() {
            let depth = binders.len().saturating_add(fields.len());
            match (parameter_for(own, slot), slot.sort) {
                (Some(position), _) => earlier.push(position),
                (None, Sort::Type) => {
                    fields.push(&slot.name, Term::Universe(0));
                    earlier.push(depth);
                }
                (None, Sort::Members) => {
                    terms.binding = Binding::Curried(Selection::Plain, depth);
                    let ty = terms.type_of_slot(&slots, slot, Selection::Plain)?;
                    fields.push(&slot.name, in_order(&earlier).into_lets(ty));
                    earlier.push(depth);
                }
                (None, sort) if !Selection::Plain.has(sort) => {}
                _ => return Err(Error::Unsupported(Feature::KeptInvariants)),
            }
        }

        self.written.define(
            stated,
            Library::Contracts,
            "Bounds",
            binders,
            Term::UniverseOfBody,
            Term::Telescope(Box::new(fields.into_fields())),
        );
        Ok(())
    }

    /// Its ghost fields, under `X-kept_invariants`'s binders. `bounds` is the last of those.
    fn own_invariant(&self, scope: &Scope<'a>, bounds: usize) -> Term {
        if !self.has_ghost_fields() {
            return logic("no_invariant");
        }
        let (ends, model) = (bounds.saturating_add(1), bounds.saturating_add(2));

        let part = if self.has_invariant_by_variant() {
            "holds"
        } else {
            "read"
        };
        let mut reading = apply_all(
            self.own(part).apply(Term::Local(0)),
            values(scope, false),
        ).apply(Term::Local(ends));
        for (variable, sort) in parameters(scope) {
            if sort == Sort::Type {
                let decode = Term::project(Term::Local(variable), "decode");
                reading = reading.apply(decode.apply(Term::Local(ends)));
            }
        }

        let claim = if self.has_invariant_by_variant() {
            let mut holds = reading;
            for (variable, sort) in parameters(scope) {
                if sort == Sort::Const {
                    holds = holds.apply(Term::Local(variable));
                }
            }
            holds.apply(Term::Local(bounds)).apply(Term::Local(model))
        } else {
            apply_all(self.own("invariant"), values(scope, true))
                .apply(Term::Local(bounds))
                .apply(reading.apply(Term::Local(model)))
        };
        Term::lambda("_", Term::lambda("_", claim))
    }
}

/// The variable of each type and constant, in `X-kept_invariants`.
fn parameters(scope: &Scope<'_>) -> Vec<(usize, Sort)> {
    let mut found = Vec::new();
    for slot in scope.slots() {
        if matches!(slot.sort, Sort::Type | Sort::Const) {
            found.push((found.len().saturating_add(1), slot.sort));
        }
    }
    found
}

fn values(scope: &Scope<'_>, with_constants: bool) -> Vec<Term> {
    let mut found = Vec::new();
    for (variable, sort) in parameters(scope) {
        if sort == Sort::Type {
            found.push(Term::project(Term::Local(variable), "Value"));
        } else if with_constants {
            found.push(Term::Local(variable));
        }
    }
    found
}

fn in_order(variables: &[usize]) -> Named {
    let mut all = Named::new();
    for variable in variables {
        all.push("_", Term::Local(*variable));
    }
    all
}

/// Something there for every slot of the scope that has the bounds' members.
fn stand_ins(own: &Scope<'_>, with_members: &Scope<'_>, bounds: usize) -> Named {
    let mut all = Named::new();
    for slot in with_members.slots() {
        let field = Term::project(Term::Local(bounds), &slot.name);
        let value = match (parameter_for(own, slot), slot.sort) {
            (Some(position), Sort::Type) => logic("unnamed").apply(Term::Local(
                position.saturating_add(1),
            )),
            (Some(position), _) => Term::Local(position.saturating_add(1)),
            (None, Sort::Type) => logic("unread").apply(field),
            (None, Sort::Members) => field,
            (None, Sort::Witness) => logic("unseen_witness"),
            _ => logic("unseen_lifetime"),
        };
        all.push("_", value);
    }
    all
}

/// Like `T-Item`. A bound that isn't kept still takes its associated types' names.
pub(crate) fn names_of_types(item: ItemRef<'_>, bound: BoundRef<'_>) -> Vec<String> {
    let (Some(subject), mut names) = (subject_name(item, bound), Vec::new()) else {
        return Vec::new();
    };
    for part in bound.of.parts().iter().skip(1) {
        match *part {
            PartRef::Type(name) => names.push(format!("{subject}-{name}")),
            PartRef::Family(family) => names.push(format!("{subject}-{}", family.item().name())),
            PartRef::Witness(_) => {}
        }
    }
    names
}

fn subject_name(item: ItemRef<'_>, bound: BoundRef<'_>) -> Option<String> {
    let Head::Parameter(index) = bound.subject.head() else {
        return None;
    };
    match item.parameters().get(index as usize).copied() {
        Some(ParameterRef::Type(name)) => Some(String::from(name)),
        _ => None,
    }
}

/// Like `T-Lend`, for each bound on a parameter that can't be kept.
pub(super) fn unkept_names(item: ItemRef<'_>) -> Vec<String> {
    let mut names = Vec::new();
    for parameter in item.parameters() {
        if let ParameterRef::Witness(bound) = parameter
            && !can_be_kept(bound)
            && let Some(subject) = &subject_name(item, bound)
        {
            names.push(format!("{subject}-{}", bound.of.item().name()));
        }
    }
    names
}
