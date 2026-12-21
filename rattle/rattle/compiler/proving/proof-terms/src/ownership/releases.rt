// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The last value of each `&mut` that is inside a variable, or in memory.

mod ended;
mod repeated;

use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::tables::Relabeling;
use crate::handles::{Place, Variable};
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Node, count, plus};
use crate::terms::forms::{Borrowed, Form};
use crate::terms::instances::Type;
use crate::walks::{Fold, Pending, Visit};
use repeated::Law;
pub(crate) use repeated::Named;
use types::{Access, Head, HeadRef, ProofView};

/// The keys that a function begins are `u32`s, so they are all below this.
pub(crate) const FIRST_RETIRED_KEY: u64 = u32::MAX as u64 + 1;

/// What a row of the table of types has for each of its laws.
#[derive(Default, Drop)]
pub(crate) struct ReleaseLaws<'a> {
    pub(crate) positions: Vec<Expr<'a>>,
    pub(crate) claims: Vec<Expr<'a>>,
    pub(crate) laws: Vec<Expr<'a>>,
}

/// A variant of `ty`. `whole` is the type's decoder, or a value of it.
#[derive(Drop)]
struct Variant<'a, T> {
    ty: Type<'a>,
    number: u32,
    fields: Vec<Type<'a>>,
    whole: T,
}

#[derive(Drop)]
enum Release<'a> {
    Type(Type<'a>),
    /// With the type's decoder.
    Variant(Variant<'a, Expr<'a>>),
}

#[derive(Drop)]
enum Releasing<'a> {
    Variants(Type<'a>, Expr<'a>),
    Fields(Variant<'a, Expr<'a>>),
    /// With the array's length.
    Elements(Expr<'a>),
}

impl<'a> Builder<'a> {
    pub(crate) fn keys_in(&self, region: Expr<'a>) -> Vec<Expr<'a>> {
        let (mut rest, mut keys) = (region, Vec::new());
        while let Some((first, others)) = self.exprs.split(rest, "cons") {
            keys.push(first);
            rest = others;
        }
        keys
    }

    pub(crate) fn is_local_key(&self, key: Expr<'a>) -> bool {
        self.local_key(key).is_some()
    }

    pub(crate) fn local_key(&self, key: Expr<'a>) -> Option<u32> {
        match self.exprs.node(key) {
            Node::Number(it) if it >= self.first_local_key() as u64 && it < FIRST_RETIRED_KEY =>
                Some(it as u32),
            _ => None,
        }
    }

    // Steps

    /// Nothing in the place is used or dropped again.
    pub(crate) fn give_up(&mut self, place: Place<'a>) -> Result<(), Unsupported> {
        let mut pending = Pending::of(place);
        while let Some(part) = pending.next() {
            pending.enter(self.give_up_whole(part)?);
        }
        Ok(())
    }

    /// Before a write to a part of a variable. The write itself ends a plain `&mut`.
    pub(crate) fn give_up_overwritten(&mut self, place: Place<'a>) -> Result<(), Unsupported> {
        let (places, ty) = (self.function.places(), self.type_of(place));
        let whole = places.of(places.root(place));
        if place == whole || self.is_mut(place) || !self.has_mut(&ty, &self.lifetimes_in(&ty)) {
            return Ok(());
        }

        // The checker can't leave a hole in an element, or behind a `&pin mut`.
        let may_be_empty = self.array_around(place).is_none() && !self.is_projecting(whole);
        if may_be_empty && self.is_whole(place) && !self.may_be_moved(place) {
            self.guard_above(place)?;
            self.give_up(place)?;
        }
        Ok(())
    }

    /// Gives it up, or gives the parts to give up in its place.
    fn give_up_whole(&mut self, place: Place<'a>) -> Result<Vec<Place<'a>>, Unsupported> {
        // Most derived drops show nothing.
        let own = self.own.signature().implementation();
        if self.is_receiver(place)
            && matches!(own, types::Implementation::Derived)
            && !self.shows_its_fields()
        {
            return Ok(Vec::new());
        }
        if self.is_receiver(place)
            && let Some(contents) = self
                .function
                .places()
                .find(place, crate::handles::Step::Deref)
        {
            return Ok(vec![contents]);
        }

        let ty = self.type_of(place);
        if self.may_be_moved(place)
            || self.is_lent_whole(place)
            || !self.has_mut(&ty, &self.lifetimes_in(&ty))
        {
            return Ok(Vec::new());
        }

        // No step can reach memory whose type the body never names.
        let root = self.function.places().root(place);
        let held = self.binding(root).ty;
        if self.is_receiver(self.function.places().of(root)) && self.mir_type(&held).is_none() {
            return Ok(Vec::new());
        }

        let (slice, object) = (self.as_slice(place, &ty), self.as_mut_object(place, &ty));
        if self.shows_fields_of(place) {
            return self.give_up_fields(place);
        }
        if !self.is_whole(place) && !self.is_mut(place) && slice.is_none() && object.is_none() {
            return self.give_up_fields(place);
        }

        self.break_above(place)?;
        let is_alive = !self.first_has_ended(&ty);
        if let Some((_, element)) = slice
            && is_alive
        {
            self.release_slice(place, element)?;
        } else if let Some(it) = object
            && is_alive
        {
            self.release_object(place, it)?;
        } else if let Some(it) = self.as_unique(place, &ty)
            && is_alive
        {
            if self.is_projecting(place) {
                self.release_pinning(root);
            } else {
                let found = self.locate_reference(place)?;
                self.step("release_part", &[found]);
            }
            self.learn_last_value(place, &it.target);
        } else {
            self.give_up_all(place)?;
        }
        self.set_value(place, self.value_at(place));
        self.note_moved(place);
        Ok(Vec::new())
    }

    pub(crate) fn is_lent_whole(&self, place: Place<'a>) -> bool {
        for loan in &self.state.loans {
            if self.contains(loan.place, place) && !(loan.is_of_elements && loan.place == place) {
                return true;
            }
        }
        false
    }

    pub(crate) fn has_moved_part(&self, place: Place<'a>) -> bool {
        for other in &self.state.maybe_moved {
            if self.contains(place, *other) {
                return true;
            }
        }
        for other in &self.state.partly_spent {
            if self.contains(place, *other) {
                return true;
            }
        }
        false
    }

    /// What stands for an ended key in the type of a variable that is still to be dropped.
    pub(crate) fn retired_key(&self, variable: Variable<'a>, number: u32) -> Expr<'a> {
        let owner = plus(variable.index(), 1) as u64;
        self.exprs.add(Node::Number(owner << 32 | number as u64))
    }

    /// For a retired key, the number of the one that it stands for.
    pub(crate) fn retired_number(&self, key: Expr<'a>) -> Option<u32> {
        match self.exprs.node(key) {
            Node::Number(it) if it >= FIRST_RETIRED_KEY => Some((it % FIRST_RETIRED_KEY) as u32),
            _ => None,
        }
    }

    pub(crate) fn has_retired_key(&self, region: Expr<'a>) -> bool {
        let x = self.exprs;
        self.keys_in(region).iter().any(
            |key| matches!(x.node(*key), Node::Number(it) if it >= FIRST_RETIRED_KEY),
        )
    }

    pub(crate) fn retired_count(&self, ty: &Type<'a>) -> usize {
        let mut keys = Vec::new();
        for region in &self.lifetimes_in(ty) {
            keys.extend_from_slice(&self.keys_in(*region));
        }
        let x = self.exprs;
        keys.retain(|key| matches!(x.node(*key), Node::Number(it) if it >= FIRST_RETIRED_KEY));
        keys.len()
    }

    pub(crate) fn has_ended(&self, region: Expr<'a>) -> bool {
        if self.has_retired_key(region) {
            return true;
        }
        for key in &self.keys_in(region) {
            if (self.is_local_key(*key) && !self.state.alive.contains(key))
                || self.dangling_parameters().iter().any(|it| it.1 == *key)
            {
                return true;
            }
        }
        false
    }

    /// Whether the type's first lifetime has.
    pub(crate) fn first_has_ended(&self, ty: &Type<'a>) -> bool {
        matches!(self.lifetimes_in(ty).first(), Some(it) if self.has_ended(*it))
    }

    pub(crate) fn note_retired(&mut self, variable: Variable<'a>, key: u32) {
        let mut it = self.binding(variable);
        it.ty = self.with_retired(variable, &it.ty, &[key]);
        self.rebind(&it);
    }

    pub(crate) fn with_retired(
        &self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        ended: &[u32],
    ) -> Type<'a> {
        let mut regions = Vec::new();
        for region in &self.lifetimes_in(ty) {
            let mut keys = Vec::new();
            for key in &self.keys_in(*region) {
                let mut new = *key;
                for number in ended {
                    if *key == self.exprs.number(*number) {
                        new = self.retired_key(variable, *number);
                    }
                }
                keys.push(new);
            }
            regions.push((*region, self.exprs.list(&keys)));
        }
        self.with_lifetimes(ty, &regions)
    }

    /// A derivation's type for a variable still has the keys that have ended.
    pub(crate) fn retire_ended(
        &self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        alive: &[Expr<'a>],
    ) -> Type<'a> {
        let mut ended = Vec::new();
        for region in &self.lifetimes_in(ty) {
            for key in &self.keys_in(*region) {
                if let Some(number) = self.local_key(*key)
                    && !alive.contains(key)
                {
                    ended.push(number);
                }
            }
        }
        self.with_retired(variable, ty, &ended)
    }

    // The table. `ending` has some of a general type's lifetimes.

    /// With no key, they all end.
    pub(crate) fn ending_in(&self, ty: &Type<'a>, key: Option<Expr<'a>>) -> Vec<Expr<'a>> {
        let mut ending = Vec::new();
        for (position, region) in self.lifetimes_in(ty).iter().enumerate() {
            if !matches!(key, Some(it) if !self.keys_in(*region).contains(&it)) {
                ending.push(self.at_position("regions", position));
            }
        }
        ending
    }

    pub(crate) fn release_law(
        &mut self,
        ty: &Type<'a>,
        key: Option<Expr<'a>>,
    ) -> Result<(u32, Vec<Expr<'a>>), Unsupported> {
        self.check_size(ty);
        self.check_stated()?;
        let ending = self.ending_in(ty, key);
        let (listed, released) = (self.exprs.list(&ending), &mut self.row(ty).released);
        let number = released.iter().take_while(|it| **it != listed).count();
        if number == released.len() {
            released.push(listed);
        }
        Ok((count(number), ending))
    }

    pub(crate) fn release_laws(&mut self, ty: &Type<'a>) -> ReleaseLaws<'a> {
        let (x, mut all) = (self.exprs, ReleaseLaws::default());
        for listed in &self.row(ty).released.clone() {
            let (ending, mut positions) = (self.keys_in(*listed), Vec::new());
            for lifetime in &ending {
                positions.push(self.position_of(*lifetime));
            }
            all.positions.push(x.list(&positions));

            let fixed = self.at_static(ty);
            let (old, new) = (
                self.decode(&fixed, x.the("old")),
                self.decode(&fixed, x.the("new")),
            );
            let claim = x.call(
                "Both",
                &[
                    self.ended(ty, &ending, Typed::fixed(old)).term,
                    x.call("Equal", &[self.value_type(ty), new, old]),
                ],
            );
            all.claims.push(x.function(&["ends", "old", "new"], claim));

            let named = self.name_repeated(ty, &ending);
            let (ended, holds) = (
                self.ended(ty, &ending, Typed::fixed(x.the("value"))).term,
                self.releases(ty, &ending, &named),
            );
            all.laws.push(x.value(&[
                ("Value", self.value_type(ty)),
                ("decode", self.decoder(ty)),
                ("Ended", x.function(&["value"], ended)),
                (
                    "holds",
                    x.function(&["regions", "ending", "all_end"], holds),
                ),
                (
                    "says",
                    x.constantly(x.function(&["old", "new", "fact"], x.the("fact"))),
                ),
            ]));
        }
        all
    }

    // The law of a type

    /// It decodes alike at any lifetimes.
    pub(crate) fn at_static(&self, ty: &Type<'a>) -> Type<'a> {
        self.relabeled(ty, Relabeling::Static)
    }

    pub(crate) fn decoder(&self, ty: &Type<'a>) -> Expr<'a> {
        let (x, ty) = (self.exprs, self.at_static(ty));
        x.function(&["ends", "model"], self.decode(&ty, x.the("model")))
    }

    /// Each variant's fields. A type that defines what it owns has none, and its `Drop` speaks for it.
    pub(crate) fn field_types(&mut self, ty: &Type<'a>) -> Vec<Vec<Type<'a>>> {
        match ty.named {
            // This ends any walk over a huge type.
            _ if self.check_stated().is_err() => Vec::new(),
            HeadRef::Named(it) if self.seen(it).get().proof_view() != ProofView::Custom =>
                self.declared_fields(it, ty),
            _ if ty.head == Head::Tuple => vec![ty.parts.clone()],
            _ => Vec::new(),
        }
    }

    /// For a `&mut`, the position of its lifetime among those that end.
    fn ending_position(&self, ty: &Type<'a>, ending: &[Expr<'a>]) -> Option<usize> {
        let own = as_unique(ty)?.lifetime;
        ending.iter().position(|it| *it == own)
    }

    pub(crate) fn has_mut(&mut self, ty: &Type<'a>, ending: &[Expr<'a>]) -> bool {
        let (mut pending, mut seen) = (Pending::of(ty.clone()), Vec::new());
        while let Some(part) = pending.next() {
            if self.ending_position(&part, ending).is_some() {
                return true;
            }

            if let Form::Array { element, .. } = part.form() {
                pending.enter(vec![element.clone()]);
            } else if as_unique(&part).is_none()
                && self.releases_by_fields(part.named)
                && self.is_first_visit(&part, &mut seen)
            {
                let mut variants = self.field_types(&part);
                while let Some(fields) = variants.pop() {
                    pending.enter(fields);
                }
            }
        }
        false
    }

    /// The law needs all of the fields, and a decoder that computes.
    fn releases_by_fields(&self, head: HeadRef<'a>) -> bool {
        !self.has_hidden_fields(head) && !self.is_recursive(head)
    }

    /// The last comes first.
    fn variants_with<T: Copy>(&mut self, ty: &Type<'a>, whole: T) -> Vec<Variant<'a, T>> {
        let (mut left, mut variants) = (self.field_types(ty), Vec::new());
        while let Some(fields) = left.pop() {
            variants.push(Variant {
                ty: ty.clone(),
                number: count(left.len()),
                fields,
                whole,
            });
        }
        variants
    }

    /// It cites these for their types.
    fn releases_with(&mut self, ty: &Type<'a>, ending: &[Expr<'a>], laws: &[Law<'a>]) -> Expr<'a> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(Release::Type(ty.clone())));
        loop {
            visit = match visit {
                Visit::Enter(Release::Type(ty)) if let Some(law) = self.law_among(laws, &ty) =>
                    fold.value(law),
                Visit::Enter(Release::Type(ty)) => self.enter_release(&mut fold, &ty, ending),
                Visit::Leave(Releasing::Variants(ty, decoder), laws) => fold.value(
                    self.enum_releases(&ty, decoder, &laws),
                ),
                Visit::Enter(Release::Variant(it)) => {
                    let mut fields = Vec::new();
                    for field in it.fields.iter().rev() {
                        fields.push(Release::Type(field.clone()));
                    }
                    fold.after(fields, Releasing::Fields(it))
                }
                Visit::Leave(Releasing::Fields(it), laws) => fold.value(self.variant_releases(
                    &it, &laws,
                )),
                Visit::Leave(Releasing::Elements(length), law) => {
                    let x = self.exprs;
                    let rule = x.call("array_releases", &[self.has_slices()]);
                    fold.value(x.apply(x.apply(rule, &law), &[length]))
                }
                Visit::Done(law) => return law,
            };
        }
    }

    fn enter_release(
        &mut self,
        fold: &mut Fold<Release<'a>, Releasing<'a>, Expr<'a>>,
        ty: &Type<'a>,
        ending: &[Expr<'a>],
    ) -> Visit<Release<'a>, Releasing<'a>, Expr<'a>> {
        let (x, decoder) = (self.exprs, self.decoder(ty));
        if !self.has_mut(ty, ending) {
            return fold.value(x.call(
                "nothing_to_release",
                &[x.the("ending"), self.type_name(ty), decoder],
            ));
        }

        if let Some(position) = self.ending_position(ty, ending)
            && let Some(Borrowed { target: part, .. }) = as_unique(ty)
        {
            let rule = match ty.form() {
                Form::Slice { .. } => x.call(
                    "mut_slice_releases",
                    &[
                        self.has_slices(),
                        x.call("concrete_of", &[self.type_name(ty)]),
                    ],
                ),
                Form::Object { .. } => x.call(
                    "mut_dyn_releases",
                    &[self.own_givens(), self.type_name(ty), x.refl()],
                ),
                Form::PinnedObject(_) => x.call(
                    "pin_dyn_releases",
                    &[
                        self.own_givens(),
                        self.type_name(ty),
                        x.refl(),
                        self.has_pins(),
                    ],
                ),
                Form::Reference(Access::Pinned, _) => x.call(
                    "pin_mut_releases",
                    &[self.has_pins()],
                ),
                _ => x.library("mut_releases"),
            };
            return fold.value(x.apply(
                rule,
                &[
                    self.type_name(part),
                    self.decoder(part),
                    self.listed_part(x.the("all_end"), position),
                ],
            ));
        }

        if let Form::Array { element, length } = ty.form() {
            let each = vec![Release::Type(element.clone())];
            return fold.after(each, Releasing::Elements(self.constant(length)));
        }

        let mut variants = Vec::new();
        for variant in self.variants_with(ty, decoder) {
            if !self.has_constructors(ty.named) {
                return Visit::Enter(Release::Variant(variant));
            }
            variants.push(Release::Variant(variant));
        }
        fold.after(variants, Releasing::Variants(ty.clone(), decoder))
    }

    fn enum_releases(
        &mut self,
        ty: &Type<'a>,
        decoder: Expr<'a>,
        variants: &[Expr<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        let mut law = x.library("no_variants_release");
        for variant in variants {
            law = x.apply(*variant, &[law]);
        }
        x.call("enum_releases", &[decoder, self.declared(ty), law])
    }

    /// A record's law, or a function of the later variants' law.
    fn variant_releases(&mut self, it: &Variant<'a, Expr<'a>>, laws: &[Expr<'a>]) -> Expr<'a> {
        let (x, ty) = (self.exprs, &it.ty);
        let mut fields = x.call("no_fields_release", &[x.the("ending")]);
        for law in laws {
            fields = x.call("fields_release", &[*law, fields]);
        }

        let (build, computes) = (
            x.function(
                &["fields"],
                self.built(ty, it.number, it.fields.len(), x.the("fields")),
            ),
            x.constantly(x.constantly(x.refl())),
        );
        let stays_valid = self.stays_valid(it);
        if self.has_constructors(ty.named) {
            return x.call("variants_release", &[fields, build, computes, stays_valid]);
        }

        let mut parts = x.unit();
        for index in (0..it.fields.len()).rev() {
            parts = x.pair(
                self.member(ty, Typed::fixed(x.the("value")), index).term,
                parts,
            );
        }
        x.call(
            "struct_releases",
            &[
                it.whole,
                self.declared(ty),
                fields,
                stays_valid,
                x.refl(),
                build,
                x.function(&["value"], parts),
                computes,
                x.constantly(x.refl()),
            ],
        )
    }

    /// That the invariant holds of any fields that decode alike.
    fn stays_valid(&self, it: &Variant<'a, Expr<'a>>) -> Expr<'a> {
        let (x, length, mut fields) = (self.exprs, it.fields.len(), Vec::new());
        let (alike, mut proof) = (x.on(x.the("alike")), x.the("valid"));
        for index in 0..length {
            fields.push(Typed::fixed(self.listed_part(alike, index)));
        }

        let whole = Typed::fixed(self.built(&it.ty, it.number, length, alike));
        if self.has_invariant(it.ty.head)
            && let Some(claim) = self.invariant_of(&it.ty, whole, it.number, &fields)
        {
            proof = x.call("backward", &[x.along(claim.term), proof]);
        }
        x.constantly(x.constantly(x.constantly(x.function(&["alike", "valid"], proof))))
    }

    fn listed_part(&self, pairs: Expr<'a>, index: usize) -> Expr<'a> {
        let mut rest = pairs;
        for _ in 0..index {
            rest = self.exprs.field(rest, "1");
        }
        self.exprs.field(rest, "0")
    }

    /// A field of a struct's or a tuple's value.
    pub(crate) fn member(&self, ty: &Type<'a>, whole: Typed<'a>, index: usize) -> Typed<'a> {
        let x = self.exprs;
        if let Some(definition) = self.definition(ty.named) {
            if ty.head == Head::Tuple {
                return whole;
            }
            return whole.field(x, &self.own_field_name(definition, index));
        }
        whole.tuple_field(x, index, ty.parts.len())
    }

    /// A variant's value, from nested pairs of its fields'.
    fn built(&self, ty: &Type<'a>, variant: u32, length: usize, pairs: Expr<'a>) -> Expr<'a> {
        let mut values = Vec::new();
        for index in 0..length {
            values.push(self.listed_part(pairs, index));
        }

        if ty.head == Head::Tuple && length > 0 {
            let mut fields = Vec::new();
            for value in &values {
                fields.push(Typed::fixed(*value));
            }
            return Typed::tuple(self.exprs, &fields).term;
        }
        match values.pop() {
            Some(last) => self.exprs.apply(
                self.exprs.apply(self.constructor(ty, variant), &values),
                &[last],
            ),
            None => self.constructor(ty, variant),
        }
    }
}

/// If it is a `&mut` or a `&pin mut`.
fn as_unique<'t, 'a>(ty: &'t Type<'a>) -> Option<&'t Borrowed<'a>> {
    match ty.form() {
        Form::Reference(Access::Unique | Access::Pinned, it)
        | Form::Slice {
            is_mut: true,
            elements: it,
        }
        | Form::PinnedObject(it)
        | Form::Object {
            is_mut: true,
            object: it,
        } => Some(it),
        _ => None,
    }
}
