// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sharing a place, and reading one that is behind a `&` or under a shared loan.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Place, Step, Variable};
use crate::ownership::ancestors::Link;
use crate::ownership::elements::Element;
use crate::ownership::places::CURSOR;
use crate::ownership::values::{Typed, Value, field_of};
use crate::terms::expr::{Expr, count, plus};
use crate::terms::forms::Borrowed;
use crate::terms::instances::Type;
use stack::Stack;
use types::{Access, Head};

/// One that may be out. The checker knows exactly, and this only chooses between its steps.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) struct Loan<'a> {
    pub(crate) place: Place<'a>,
    pub(crate) key: Expr<'a>,
    /// The place is a slice or a `&mut dyn`, and only what it points to is lent.
    pub(crate) is_of_elements: bool,
    pub(crate) is_unique: bool,
}

/// A place that is some fields behind a `&` in a local.
#[derive(Clone, Copy)]
struct Anchored<'a> {
    local: u32,
    referent_type: Expr<'a>,
    fields: Expr<'a>,
    region: Expr<'a>,
}

/// The way to a place from the last reference or element.
#[derive(Drop)]
struct Behind<'a> {
    /// The nearest to the place comes first.
    links: Vec<Link<'a>>,
    reference: Place<'a>,
    element: Option<Element<'a>>,
}

#[derive(Drop)]
enum Load<'a> {
    /// The local that has a `&`.
    Done(u32, Borrowed<'a>),
    /// The reference is behind another.
    Waits(Loading<'a>, Borrowed<'a>),
}

#[derive(Clone, Copy)]
enum Loading<'a> {
    Follow,
    Read(Expr<'a>),
}

impl<'a> Builder<'a> {
    pub(crate) fn note_lent(&mut self, place: Place<'a>, access: Access, key: Expr<'a>) {
        self.note_loan(Loan {
            place,
            key,
            is_of_elements: false,
            is_unique: access != Access::Shared,
        });
    }

    /// Of a slice or a `&mut dyn`.
    pub(crate) fn note_elements_lent(&mut self, slice: Place<'a>, is_unique: bool, key: Expr<'a>) {
        self.note_loan(Loan {
            place: slice,
            key,
            is_of_elements: true,
            is_unique,
        });
    }

    pub(crate) fn note_loan(&mut self, loan: Loan<'a>) {
        if !self.state.loans.contains(&loan) {
            self.state.loans.push(loan);
        }
    }

    /// It empties each variable in memory whose type has the key from before.
    pub(crate) fn begin_lifetime(&mut self, key: Expr<'a>) {
        for it in &self.state.variables.clone() {
            if !self.is_in_local(it.variable) && self.mentions(&it.ty, key) {
                self.note_moved(self.function.places().of(it.variable));
            }
        }
        self.step("begin_lifetime", &[key]);
        self.state.alive.push(key);
    }

    pub(crate) fn note_ended(&mut self, key: Expr<'a>) {
        self.state.alive.retain(|it| *it != key);
        self.state.loans.retain(|it| it.key != key);
    }

    pub(crate) fn may_be_lent(&self, place: Place<'a>) -> bool {
        for loan in &self.state.loans {
            if self.contains(loan.place, place) || self.contains(place, loan.place) {
                return true;
            }
        }
        false
    }

    pub(crate) fn is_behind_shared(&self, place: Place<'a>) -> bool {
        let mut next = place;
        loop {
            if let Some(element) = self.element_at(next) {
                return matches!(&element.reference, Some(it) if it.head == Head::Reference(Access::Shared));
            }
            let Some((parent, _)) = self.function.places().split(next) else {
                return false;
            };
            if self.head_of(parent) == Head::Reference(Access::Shared) {
                return true;
            }
            next = parent;
        }
    }

    /// Whether a read of it needs `seen_step`.
    pub(crate) fn is_only_seen(&self, place: Place<'a>) -> bool {
        self.is_behind_shared(place) || (self.is_in_memory(place) && self.may_be_lent(place))
    }

    /// A step that sets a local from such a place.
    pub(crate) fn seen_step(
        &mut self,
        name: &str,
        local: u32,
        ty: &Type<'a>,
        place: Place<'a>,
        more: &[Expr<'a>],
    ) -> Result<(), Unsupported> {
        let (x, kind) = (self.exprs, self.kind(ty));
        let step = x.call(name, &[x.number(local), kind]);

        if self.is_behind_shared(place) {
            let it = self.anchor(place)?;
            return Ok(self.see_behind(step, it, local, more));
        }
        self.see_under_loan(step, place, more)
    }

    fn see_behind(&mut self, step: Expr<'a>, it: Anchored<'a>, local: u32, more: &[Expr<'a>]) {
        let x = self.exprs;
        let seen = x.call(
            "behind_shared",
            &[x.number(it.local), it.referent_type, it.fields],
        );
        self.add_step(x.apply(x.apply(step, &[seen]), more));
        self.leave_anchor(it, local);
    }

    fn see_under_loan(
        &mut self,
        step: Expr<'a>,
        place: Place<'a>,
        more: &[Expr<'a>],
    ) -> Result<(), Unsupported> {
        let x = self.exprs;
        let unused = x.number(plus(self.first_local_key(), count(self.derivation.steps().len())));
        self.step("begin_lifetime", &[unused]);
        let found = self.reach(place, 0)?;
        self.add_step(x.apply(
            x.apply(step, &[x.call("under_loan", &[unused, found])]),
            more,
        ));
        self.step("end_lifetime", &[unused]);
        Ok(())
    }

    pub(crate) fn share(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        key: Expr<'a>,
        place: Place<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        // The variable's type may have shorter lifetimes than the place's.
        let (x, referent) = (self.exprs, self.type_of(place));
        let own = self.shared_type(self.borrowed(ty)?.lifetime, &referent);
        if self.is_behind_shared(place) {
            let it = self.anchor(place)?;
            self.setting_step(
                "reborrow",
                variable,
                &own,
                &[x.number(it.local), it.referent_type, it.fields],
            );
            self.leave_anchor(it, self.local_of(variable));
        } else if self.is_pinned_place(place) {
            let (found, kind) = (self.reach_pinned(place)?, self.kind(&own));
            let step = x.call(
                "share_pinned_place",
                &[self.local(variable), kind, key, found],
            );
            self.step("with_pin", &[step]);
            self.note_lent(place, Access::Shared, key);
        } else {
            let found = self.reach(place, 0)?;
            self.setting_step("share", variable, &own, &[key, found]);
            self.note_lent(place, Access::Shared, key);
        }

        self.shorten_to(variable, &own, ty);

        let now = self.value_at(place);
        Ok(Value {
            model: now.model,
            typed: Typed::record(x, &[(String::from("now"), now.typed)]),
        })
    }

    /// Gives a variable that was just set at the type `own` its declared one.
    pub(crate) fn shorten_to(&mut self, variable: Variable<'a>, own: &Type<'a>, ty: &Type<'a>) {
        let lifetimes = self.all_lifetimes(ty);
        if self.all_lifetimes(own) != lifetimes {
            self.step(
                "shorten",
                &[self.local(variable), self.exprs.list(&lifetimes)],
            );
        }
    }

    /// Opens each struct above a place that is behind a `&`, unless it takes code to load that.
    pub(crate) fn open_behind(&mut self, place: Place<'a>) -> Result<(), Unsupported> {
        if self.is_whole_local(self.behind(place).reference) {
            self.anchor(place)?;
        }
        Ok(())
    }

    /// The last reference on the way goes in the cursor, unless it is a variable.
    fn anchor(&mut self, place: Place<'a>) -> Result<Anchored<'a>, Unsupported> {
        let (mut waiting, mut behind) = (Stack::new(), self.behind(place));
        let mut it = loop {
            match self.load_reference(&behind)? {
                Load::Done(local, it) => {
                    break self.anchor_at(&behind, local, it.lifetime, &it.target)?;
                }
                Load::Waits(loading, borrowed) => {
                    let outer = self.behind(behind.reference);
                    waiting.push((std::mem::replace(&mut behind, outer), loading, borrowed));
                }
            }
        };
        while let Some((inner, loading, borrowed)) = waiting.pop() {
            let region = self.after_anchor(loading, &borrowed, it);
            it = self.anchor_at(&inner, self.scratch(CURSOR), region, &borrowed.target)?;
        }
        Ok(it)
    }

    fn behind(&self, place: Place<'a>) -> Behind<'a> {
        let (places, mut links) = (self.function.places(), Vec::new());
        let mut reference = place;
        let mut element = self.element_at(place);
        while element.is_none()
            && let Some((parent, step)) = places.split(reference)
        {
            let below = std::mem::replace(&mut reference, parent);
            if step == Step::Deref {
                break;
            }
            links.push(Link {
                parent,
                step,
                place: below,
            });
            element = self.element_at(parent);
        }
        Behind {
            links,
            reference,
            element,
        }
    }

    fn anchor_at(
        &mut self,
        behind: &Behind<'a>,
        local: u32,
        region: Expr<'a>,
        referent: &Type<'a>,
    ) -> Result<Anchored<'a>, Unsupported> {
        self.check_not_dangling(region)?;
        let x = self.exprs;
        let referent_type = x.number(self.type_number(referent));

        for position in (0..behind.links.len()).rev() {
            let (outer, above) = (behind.links[position].parent, &behind.links[position + 1..]);
            if self.needs_opening(outer) {
                let (ty, fields) = (self.type_of(outer), self.fields_along(above)?);
                let number = x.number(self.type_number(&ty));
                self.step(
                    "shape_behind",
                    &[number, x.number(local), referent_type, x.list(&fields)],
                );
                self.learn_fields(outer);
                self.note_field_facts_behind(outer, local, region, referent, above);
            }
            if self.is_new_invariant(outer) {
                let (ty, fields) = (self.type_of(outer), self.fields_along(above)?);
                let number = x.number(self.type_number(&ty));
                self.step(
                    "recall_behind",
                    &[number, x.number(local), referent_type, x.list(&fields)],
                );
                self.learn_invariant(outer);
            }
        }
        Ok(Anchored {
            local,
            referent_type,
            fields: x.list(&self.fields_along(&behind.links)?),
            region,
        })
    }

    fn load_reference(&mut self, behind: &Behind<'a>) -> Result<Load<'a>, Unsupported> {
        if let Some(it) = &behind.element {
            return Ok(Load::Done(it.local, it.borrowed.clone()));
        }
        let reference = behind.reference;
        let (x, ty, cursor) = (self.exprs, self.type_of(reference), self.scratch(CURSOR));
        let Some(borrowed) = ty.borrowed() else {
            return self.unsupported("a load of this kind of reference");
        };

        if self.is_whole_local(reference) {
            let local = self.local_of(self.function.places().root(reference));
            return Ok(Load::Done(local, borrowed.clone()));
        }
        if self.is_mut(reference) || self.is_pinning(reference) {
            return Ok(Load::Waits(Loading::Follow, borrowed.clone()));
        }

        if self.is_only_seen(reference) {
            let step = x.call("read_seen", &[x.number(cursor), self.kind(&ty)]);
            if self.is_behind_shared(reference) {
                return Ok(Load::Waits(Loading::Read(step), borrowed.clone()));
            }
            self.see_under_loan(step, reference, &[])?;
        } else {
            let (found, kind) = (self.reach(reference, cursor)?, self.kind(&ty));
            self.step("read", &[x.number(cursor), kind, found]);
        }
        Ok(Load::Done(cursor, borrowed.clone()))
    }

    /// Gives the lifetime of the `&` that the cursor then has.
    fn after_anchor(
        &mut self,
        loading: Loading<'a>,
        borrowed: &Borrowed<'a>,
        it: Anchored<'a>,
    ) -> Expr<'a> {
        let (x, cursor, own) = (self.exprs, self.scratch(CURSOR), borrowed.lifetime);
        match loading {
            Loading::Follow => {
                let region = x.call("both_regions", &[it.region, own]);
                let shared = self.shared_type(region, &borrowed.target);
                let kind = self.kind(&shared);
                self.step(
                    "follow_mut",
                    &[
                        x.number(cursor),
                        kind,
                        x.number(it.local),
                        it.referent_type,
                        it.fields,
                    ],
                );
                region
            }
            Loading::Read(step) => {
                self.see_behind(step, it, cursor, &[]);
                own
            }
        }
    }

    /// The highest comes first.
    fn fields_along(&mut self, links: &[Link<'a>]) -> Result<Vec<Expr<'a>>, Unsupported> {
        if links.iter().any(|it| field_of(it.step).is_none()) {
            return self.unsupported("this use of an element");
        }

        let mut fields = Vec::new();
        for link in links.iter().rev() {
            if let Some((variant, index)) = field_of(link.step) {
                fields.push(self.field_step(link.parent, variant, index)?);
            }
        }
        Ok(fields)
    }

    /// The elements of a slice that is only read. Any loan on the slice itself has this key.
    pub(crate) fn seen_slice(
        &mut self,
        (slice, element): (Place<'a>, &Type<'a>),
        key: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, seen) = (self.exprs, self.as_seen(slice, key)?);
        let is_mut = x.truth(self.slice_access(self.named_at(slice)) == Some(true));
        let element = x.number(self.type_number(element));
        let count = x.number(self.scratch(crate::ownership::places::COUNT));
        let cursor = x.number(self.scratch(CURSOR));
        Ok(x.call("of_seen_slice", &[is_mut, seen, element, count, cursor]))
    }

    /// As the checker's `Seen`.
    pub(crate) fn as_seen(
        &mut self,
        slice: Place<'a>,
        key: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        if self.is_behind_shared(slice) {
            let it = self.anchor(slice)?;
            Ok(x.call(
                "behind_shared",
                &[x.number(it.local), it.referent_type, it.fields],
            ))
        } else if self.is_in_memory(slice) {
            Ok(x.call("under_loan", &[key, self.reach(slice, 0)?]))
        } else {
            self.unsupported("an element of a slice in a local's field, unless a `let` copies it")
        }
    }

    pub(crate) fn seen_array(&mut self, array: Place<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, it) = (self.exprs, self.anchor(array)?);
        Ok(x.call(
            "of_seen_array",
            &[x.number(it.local), it.referent_type, it.fields],
        ))
    }

    /// Shares what a `&mut [T]` or a `&mut dyn` points to, from behind a `&`.
    pub(crate) fn follow_wide(
        &mut self,
        step: &str,
        variable: Variable<'a>,
        ty: &Type<'a>,
        place: Place<'a>,
        second_word: u32,
    ) -> Result<(), Unsupported> {
        let (x, it) = (self.exprs, self.anchor(place)?);
        let (second, cursor) = (
            x.number(self.scratch(second_word)),
            x.number(self.scratch(CURSOR)),
        );
        self.setting_step(
            step,
            variable,
            ty,
            &[
                x.number(it.local),
                it.referent_type,
                it.fields,
                second,
                cursor,
            ],
        );
        Ok(())
    }

    fn leave_anchor(&mut self, it: Anchored<'a>, destination: u32) {
        if it.local == self.scratch(CURSOR) && it.local != destination {
            self.step("discard", &[self.exprs.number(it.local)]);
        }
    }
}
