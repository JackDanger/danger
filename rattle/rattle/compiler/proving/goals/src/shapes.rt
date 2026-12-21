// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hidden type's first value. Its crate's `specs/` give the shape, and its crate proves a law that such a value
//! is owned. `logic/typing/src/Shapes.antt` has the rules.

use crate::uses::of_type;
use crate::{Group, Library, Plan, Reach, Use, Uses, linking};
use antt::Term;
use base::ItemId;
use quote::quote_id;
use statements::{
    Binding, Error, Feature, Form, Named, Selection, Sort, Terms, Value, apply_all, list, logic,
    part_name,
};
use std::collections::BTreeSet;
use std::mem::replace;
use types::{DataRef, HeadRef, ItemRef, KindRef, ProofView};

/// An item of `RattleGlue.Shapes`.
pub fn of_shapes(name: &str) -> Term {
    quote::cite("RattleGlue", "Shapes", name)
}

/// A type whose crate's `specs/` export its `X-first_value`.
#[derive(Clone, Copy)]
pub struct Shaped<'a> {
    item: ItemRef<'a>,
}

impl<'a> Shaped<'a> {
    pub fn id(&self) -> ItemId {
        self.item.id()
    }

    /// Of its goal and its theorem.
    pub fn name(&self) -> String {
        part_name(self.item.path(), "first")
    }

    pub fn part(&self, suffix: &str) -> String {
        format!("{}-{suffix}", self.name())
    }

    /// Each crate that has the law defines these among its own goals.
    pub fn cases_name(&self) -> String {
        self.part(&format!("cases-in-{}", self.item.get().krate()))
    }

    fn cases(&self, krate: &str) -> Term {
        Library::Goals.cite(krate, &self.cases_name())
    }

    fn shape(&self) -> Term {
        statements::Library::Specs.cite(self.item.path(), "first_value")
    }

    /// The logic's `Law`.
    pub fn law(&self, krate: &str) -> Term {
        of_shapes("first_law")
            .apply(self.shape())
            .apply(self.cases(krate))
    }

    pub fn as_use(&self, krate: &str) -> (Use, Term) {
        let term = of_shapes("first_use")
            .apply(quote_id(self.id()))
            .apply(self.shape())
            .apply(self.cases(krate));
        (Use::First(self.id()), term)
    }

    /// `λ D Shown. (arguments) → Shown name`
    pub fn define_cases(&self) -> Result<Term, Error> {
        let mut terms = Terms::new(self.item)?;
        let (binders, slots) = bind_arguments(&mut terms, 2)?;
        let shown = Term::Local(1).apply(slots.into_lets(own_name(&terms)));
        let each = Term::lambda("Shown", binders.into_pis(shown));
        Ok(Term::lambda("D", each))
    }

    /// The declarations, and then what the law holds for.
    pub fn binders(&self) -> Result<Named, Error> {
        let (binders, _) = bind_arguments(&mut Terms::new(self.item)?, 1)?;
        Ok(Named::new().with("D", logic("Declarations")).then(binders))
    }
}

/// A type's arguments, as the variables from `first` on, and then the value of each slot. If its name keeps its
/// invariants, the last argument is the `X-Bounds` that gives those.
fn bind_arguments(terms: &mut Terms<'_>, first: usize) -> Result<(Named, Named), Error> {
    let kept = terms
        .scope
        .slots()
        .iter()
        .position(|it| it.sort == Sort::Invariants);
    let Some(count) = kept else {
        return Ok((terms.bind(Selection::Identity, first)?, Named::new()));
    };

    let mut binders = terms.bind_some(Selection::Identity, first, count)?;
    let (item, mut slots) = (terms.item.get(), Named::new());
    let mut bounds = of_type(item, "Bounds");
    let mut invariants = of_type(item, "kept_invariants").apply(Term::Local(0));
    for slot in terms.scope.slots() {
        if !Selection::Identity.has(slot.sort) || slot.index == count {
            continue;
        }
        if slot.index > count {
            return Err(Error::Unsupported(Feature::KeptInvariants));
        }

        slots.push(&slot.name, terms.variable(slot));
        if slot.sort == Sort::Type {
            bounds = bounds.apply(Term::project(terms.variable(slot), "Value"));
            invariants = invariants.apply(logic("seen").apply(terms.variable(slot)));
        } else if slot.sort == Sort::Const {
            bounds = bounds.apply(terms.variable(slot));
            invariants = invariants.apply(terms.variable(slot));
        }
    }

    let last = first.saturating_add(binders.len());
    binders.push("Self-bounds", bounds);
    slots.push("Self-invariants", invariants.apply(Term::Local(last)));
    terms.binding = Binding::Curried(Selection::Identity, last.saturating_add(1));
    Ok((binders, slots))
}

fn own_name(terms: &Terms<'_>) -> Term {
    let mut source = of_type(terms.item.get(), "source").apply(Term::Local(0));
    for slot in terms.scope.slots() {
        if Selection::Identity.has(slot.sort) {
            source = source.apply(terms.variable(slot));
        }
    }
    Term::project(source, "name")
}

impl<'a> Plan<'a> {
    pub fn shaped(&self, id: ItemId) -> Option<Shaped<'a>> {
        let item = self.closed().find(id)?;
        if !matches!(item.kind(), KindRef::Type(_)) || self.level_count(id) > 0 {
            return None;
        }

        let key = ItemId::root(item.get().krate()).child(&part_name(item.path(), "first_value"));
        if self.in_specs.contains(&key) && !(self.is_own(id) && self.is_unstated(id)) {
            Some(Shaped { item })
        } else {
            None
        }
    }

    /// Whether it is another crate's type, whose values only that crate's law shows to be owned.
    pub(crate) fn has_foreign_law(&self, id: ItemId) -> bool {
        let Some(item) = self.items().find(id) else {
            return false;
        };
        let key = ItemId::root(item.krate()).child(&part_name(item.path(), "first_values"));
        !self.is_own(id) && (self.in_specs.contains(&key) || self.shaped(id).is_some())
    }

    /// Those of other crates that a static or a type leads to.
    pub fn shaped_in(&self, id: ItemId) -> Vec<Shaped<'a>> {
        let mut all = Vec::new();
        for inner in self.reached_from(vec![id]) {
            if !self.is_own(inner) {
                all.extend(self.shaped(inner));
            }
        }
        all
    }

    /// The laws that it takes to borrow the statics among these.
    pub(crate) fn first_uses(&self, reached: &[ItemId]) -> Uses {
        let (mut uses, mut seen) = (Vec::new(), BTreeSet::new());
        for id in reached {
            if !self.has_cells(*id) {
                continue;
            }
            for it in &self.shaped_in(*id) {
                if seen.insert(it.id()) {
                    uses.push(it.as_use(self.krate()));
                }
            }
        }
        uses
    }

    /// The proof of a law assumes only other crates' laws, so none rests on itself.
    pub fn uses_for_first(&self, of: &Shaped<'_>) -> Uses {
        let mut uses = Vec::new();
        for id in self.reached_from(vec![of.id()]) {
            uses.append(&mut self.for_a_proof(id, self.uses_of(id, Reach::Partial)));
        }
        uses.retain(|it| matches!(it.0, Use::Layout(_) | Use::Ownership(_) | Use::Impl(_)));
        self.add_unseen_layouts(of.id(), &mut uses);
        for it in &self.shaped_in(of.id()) {
            uses.push(it.as_use(self.krate()));
        }
        uses
    }

    /// The logic's list of those.
    pub fn define_first_uses(&self, of: &Shaped<'_>) -> Term {
        let linked = vec![(Group::Linked, linking("linked_uses"))];
        self.uses_term(self.uses_for_first(of), linked)
    }

    /// The logic's `Inside`, under the type's `binders`.
    pub fn define_inside(&self, of: &Shaped<'a>) -> Result<Term, Error> {
        let mut terms = Terms::new(of.item)?;
        let (_, slots) = bind_arguments(&mut terms, 1)?;

        let (own, mut fields) = (terms.scope.own(), Vec::new());
        if let KindRef::Type(data) = of.item.kind() {
            fields = fields_of(&mut terms, data, &own);
        }
        let inside = Named::new()
            .with("type", own_name(&terms))
            .with("shape", of.shape())
            .with("laws", self.laws_among(self.uses_for_first(of)))
            .with("hidden", self.hidden_in(&mut terms, fields))
            .with("depth", self.law_depth());
        Ok(slots.into_lets(inside.into_record()))
    }

    /// A list with the logic's `Hidden` for each hidden type that these may hold. One that can't be written is
    /// left out, since a value needn't hold it.
    pub(crate) fn hidden_in(&self, terms: &mut Terms<'a>, types: Vec<Value<'a>>) -> Term {
        let mut all = Vec::new();
        for ty in &self.held_in(terms, types) {
            if let Form::Other(HeadRef::Named(data)) = ty.form()
                && !self.is_own(data.id())
                && let Some(it) = self.shaped(data.id())
                && let Ok(hidden) = self.hidden_at(terms, &it, ty)
            {
                all.push(hidden);
            }
        }
        list(all)
    }

    /// These types, their arguments and the fields that this crate sees, however deep.
    fn held_in(&self, terms: &mut Terms<'a>, types: Vec<Value<'a>>) -> Vec<Value<'a>> {
        // Each comes with the types that it is a field of, and none is opened inside itself.
        let mut pending = Vec::<(Value<'a>, Vec<ItemId>)>::new();
        push_each(types, &[], &mut pending);

        let mut found = Vec::new();
        while let Some((ty, mut owners)) = pending.pop() {
            if !holds_its_arguments(&ty) || has_type(&found, &ty) {
                continue;
            }

            let at = ty.arguments();
            push_each(at.values.clone(), &owners, &mut pending);
            if let Form::Other(HeadRef::Named(data)) = ty.form()
                && data.get().proof_view() != ProofView::Custom
                && !self.is_unstated(data.id())
                && !owners.contains(&data.id())
            {
                owners.push(data.id());
                push_each(fields_of(terms, *data, &at), &owners, &mut pending);
            }
            found.push(ty);
        }
        found
    }

    fn hidden_at(
        &self,
        terms: &mut Terms<'a>,
        it: &Shaped<'a>,
        ty: &Value<'a>,
    ) -> Result<Term, Error> {
        let mut arguments = arguments_of(terms.source(ty)?);
        if matches!(it.item.kind(), KindRef::Type(data) if data.get().keeps_invariants()) {
            arguments.pop();
            arguments.push(terms.bounds_of_type(it.item, &ty.arguments())?);
        }
        let case = Term::lambda("each", apply_all(Term::Innermost(0), arguments));

        Ok(
            Named::new()
                .with("id", quote_id(it.id()))
                .with("shape", it.shape())
                .with("cases", it.cases(self.krate()))
                .with("name", Term::project(terms.source(ty)?, "name"))
                .with("case", Term::lambda("Shown", case))
                .into_record(),
        )
    }
}

fn holds_its_arguments(ty: &Value<'_>) -> bool {
    matches!(
        ty.form(),
        Form::Other(HeadRef::Named(_)) | Form::Tuple(_) | Form::Array(..)
    )
}

fn has_type(all: &[Value<'_>], ty: &Value<'_>) -> bool {
    for other in all {
        if other.is_same_type(ty) {
            return true;
        }
    }
    false
}

fn push_each<'a>(
    types: Vec<Value<'a>>,
    owners: &[ItemId],
    pending: &mut Vec<(Value<'a>, Vec<ItemId>)>,
) {
    for ty in types {
        pending.push((ty, owners.to_vec()));
    }
}

fn fields_of<'a>(
    terms: &mut Terms<'a>,
    data: DataRef<'a>,
    at: &statements::Arguments<'a>,
) -> Vec<Value<'a>> {
    let mut all = Vec::new();
    for (_, fields) in &data.variants() {
        for field in fields {
            all.extend(terms.scope.evaluate(*field, at).ok());
        }
    }
    all
}

/// Those of `X-source D ..`, after the declarations.
fn arguments_of(mut source: Term) -> Vec<Term> {
    let mut arguments = Vec::new();
    while let Term::Apply(function, argument) = &mut source {
        arguments.push(replace(&mut **argument, Term::Number(0)));
        let rest = replace(&mut **function, Term::Number(0));
        source = rest;
    }
    arguments.pop();
    arguments.reverse();
    arguments
}
