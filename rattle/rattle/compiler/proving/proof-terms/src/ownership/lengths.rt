// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut [T]` keeps its length and its last value through a join or a loop that changes only its elements.
//!
//! The length's proof goes back through each write, and each equation that a loan, a join or a loop has left.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::certificate::known::Entry;
use crate::flow::joins::unused_name;
use crate::handles::steps::Join;
use crate::handles::{Place, Variable};
use crate::ownership::each::last_write;
use crate::ownership::values::{Typed, field_of};
use crate::terms::expr::{Binder, Expr, Exprs, Node};
use crate::terms::instances::Type;

#[derive(Clone, Drop)]
struct Slice<'a> {
    place: Place<'a>,
    element: Type<'a>,
}

#[derive(Clone, Drop)]
pub(crate) struct KeptLength<'a> {
    name: Binder<'a>,
    slice: Slice<'a>,
    earlier: Expr<'a>,
}

/// The length of the list that was written to, and that this one equals it.
fn before_write<'a>(x: &'a Exprs, length: Expr<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
    let (ty, list) = x.split(length, "length_in")?;
    let it = last_write(x, list)?;
    Some((
        x.call("length_in", &[ty, it.earlier]),
        x.call("length_with", &[ty, it.earlier, it.index, it.item]),
    ))
}

impl<'a> Builder<'a> {
    pub(crate) fn length_of(&self, element: &Type<'a>, elements: Typed<'a>) -> Typed<'a> {
        let x = self.exprs;
        Typed::apply(
            x,
            x.call("length_in", &[self.value_type(element)]),
            &[elements],
        )
    }

    pub(crate) fn equally_long(
        &self,
        element: &Type<'a>,
        one: Typed<'a>,
        other: Typed<'a>,
    ) -> Typed<'a> {
        self.equation(
            self.exprs.library("Natural"),
            self.length_of(element, one),
            self.length_of(element, other),
        )
    }

    /// Those that a join may have changed or got back.
    pub(crate) fn reached_slices(&self) -> Vec<Place<'a>> {
        let mut slices = Vec::new();
        for place in self.function.places().all() {
            if self.slice_access(self.named_at(place)) == Some(true) && self.is_reached(place) {
                slices.push(place);
            }
        }
        slices
    }

    /// The slices of which a loop changes only the elements, and that goals have a name for.
    pub(crate) fn changed_elements(
        &self,
        join: &Join<'a>,
        by_hand: &[Variable<'a>],
    ) -> Vec<Place<'a>> {
        let mut slices = Vec::new();
        for part in join.changed() {
            let place = part.place;
            if part.is_elements
                && self.slice_access(self.named_at(place)) == Some(true)
                && !by_hand.contains(&part.variable)
                && self.named_at_head(place) == place
            {
                slices.push(place);
            }
        }
        slices
    }

    /// The same for a join: those that have one last value on every way in.
    pub(crate) fn ending_alike(&self, changed: &[Place<'a>], ways: &[State<'a>]) -> Vec<Place<'a>> {
        let mut slices = Vec::new();
        for &place in changed {
            if self.slice_access(self.named_at(place)) == Some(true)
                && self.all_have_slice(ways, place)
                && self.all_end_alike(ways, place)
            {
                slices.push(place);
            }
        }
        slices
    }

    fn all_end_alike(&self, ways: &[State<'a>], slice: Place<'a>) -> bool {
        let x = self.exprs;
        let last = x.field(self.value_at(slice).typed.term, "new");
        for way in ways {
            if x.field(self.value_in(way, slice).typed.term, "new") != last {
                return false;
            }
        }
        true
    }

    fn all_have_slice(&self, ways: &[State<'a>], place: Place<'a>) -> bool {
        for way in ways {
            if !self.has_slice(way, place) {
                return false;
            }
        }
        true
    }

    /// Adds `SLICE-keeps_length` for each whose length is the same on every way in, unless that is known.
    pub(crate) fn keep_lengths(
        &mut self,
        entry: Entry<'a>,
        slices: &[Place<'a>],
        ways: &[State<'a>],
    ) -> Vec<KeptLength<'a>> {
        let (x, mut kept) = (self.exprs, Vec::new());
        for &place in slices {
            if !self.has_slice(&self.state, place) || !self.all_have_slice(ways, place) {
                continue;
            }

            let ty = self.type_of(place);
            let Ok(elements) = self.borrowed(&ty) else {
                continue;
            };
            let slice = Slice {
                place,
                element: elements.target.clone(),
            };
            if let Some(earlier) = self.common_length(ways, &slice) {
                let now = self.length_on(&self.state, &slice);
                let claim = x.call("Equal", &[x.library("Natural"), now, earlier]);
                let wanted = format!("{}-keeps_length", self.place_name(place));
                let name = unused_name(&wanted, &mut self.part_names(entry));
                self.add_part(entry, &name, claim, x.unit());
                kept.push(KeptLength {
                    name: x.common(&name),
                    slice,
                    earlier,
                });
            }
        }
        kept
    }

    /// Proves them on this way in.
    pub(crate) fn show_lengths(
        &self,
        kept: &[KeptLength<'a>],
    ) -> Result<Vec<(Binder<'a>, Expr<'a>)>, Unsupported> {
        let mut proofs = Vec::new();
        for it in kept {
            let equal = self.lengths_of(&self.state, &it.slice);
            match equal.iter().find(|found| found.0 == it.earlier) {
                Some(found) => proofs.push((it.name, found.1)),
                None => return self.unsupported("a loop that loses track of a slice's length"),
            }
        }
        Ok(proofs)
    }

    fn has_slice(&self, state: &State<'a>, slice: Place<'a>) -> bool {
        let mut next = slice;
        while let Some((parent, step)) = self.function.places().split(next) {
            if let Some((variant, _)) = field_of(step)
                && (self.variant_count(parent) > 1 || self.as_goals_see(next) != next)
                && !matches!(state.variant_at(parent), Some(it) if it.variant == variant)
            {
                return false;
            }
            next = parent;
        }
        matches!(state.binding(self.function.places().root(slice)), Some(it) if it.has_value)
    }

    fn length_on(&self, state: &State<'a>, slice: &Slice<'a>) -> Expr<'a> {
        let value = self.value_in(state, slice.place).typed;
        self.length_of(&slice.element, value.field(self.exprs, "old"))
            .term
    }

    /// The latest that every way in knows of, and this state doesn't.
    fn common_length(&self, ways: &[State<'a>], slice: &Slice<'a>) -> Option<Expr<'a>> {
        let (first, others) = ways.split_first()?;
        let mut common = self.lengths_of(first, slice);
        for way in others {
            let own = self.lengths_of(way, slice);
            common.retain(|it| own.iter().any(|other| other.0 == it.0));
        }

        let known = self.lengths_of(&self.state, slice);
        common.retain(|it| !known.iter().any(|other| other.0 == it.0));
        Some(common.first()?.0)
    }

    fn lengths_of(&self, state: &State<'a>, slice: &Slice<'a>) -> Vec<(Expr<'a>, Expr<'a>)> {
        self.equal_lengths(state, self.length_on(state, slice))
    }

    /// Each length that this one is known to equal, latest first, with the proof.
    pub(crate) fn equal_lengths(
        &self,
        state: &State<'a>,
        mut length: Expr<'a>,
    ) -> Vec<(Expr<'a>, Expr<'a>)> {
        let (x, mut entries) = (self.exprs, state.entries());
        let mut proof = x.refl();
        let mut all = vec![(length, proof)];
        while let Some(entry) = entries.last().copied() {
            let mut step = before_write(x, length);
            if step.is_none() {
                step = self.equation_for(entry, length);
                entries.pop();
            }
            if let Some((earlier, is_same)) = step {
                (length, proof) = (earlier, x.call("equal_in_turn", &[proof, is_same]));
                all.push((length, proof));
            }
        }
        all
    }

    fn equation_for(&self, entry: Entry<'a>, length: Expr<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, parts) = (self.exprs, self.asked.parts.of(entry));
        let wanted = x.call("Equal", &[x.library("Natural"), length]);
        for part in parts {
            if let Node::Apply(left, right) = x.node(part.ty)
                && left == wanted
            {
                return Some((right, part.term));
            }
        }
        None
    }
}
