// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An invariant inside an array or a slice.
//!
//! The checker takes it to be broken in every element at once. A goal is asked only of those that were
//! written, which the array's term lists.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::handles::{Place, Step};
use crate::ownership::ancestors::{Climb, Link};
use crate::ownership::values::{Typed, field_model, field_of};
use crate::terms::expr::{Binder, Expr, Exprs, Hole, Node};
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use crate::walks::Pending;

#[derive(Clone, Copy)]
pub(crate) struct Write<'a> {
    pub(crate) earlier: Expr<'a>,
    pub(crate) index: Expr<'a>,
    pub(crate) item: Expr<'a>,
}

/// That two indices differ.
#[derive(Clone, Copy)]
struct Condition<'a> {
    binder: Binder<'a>,
    claim: Expr<'a>,
}

/// An array on the way to the value that has the invariant.
#[derive(Clone, Drop)]
struct Level<'a> {
    element: Link<'a>,
    /// From an element to that value or to the next array, each with its struct.
    fields: Vec<(Place<'a>, u32)>,
    /// Of an element.
    value_type: Expr<'a>,
    /// What has to hold at the end of the fields.
    inner: Expr<'a>,
}

/// That the invariant holds of a value, which is a list until the depth is past the last level.
#[derive(Drop)]
struct Obligation<'a> {
    depth: usize,
    value: Expr<'a>,
    conditions: Vec<Condition<'a>>,
    proof: Hole,
}

pub(crate) fn last_write<'a>(x: &'a Exprs, list: Expr<'a>) -> Option<Write<'a>> {
    let Node::Apply(function, item) = x.node(list) else {
        return None;
    };
    let (earlier, index) = x.split(function, "list_with")?;
    Some(Write {
        earlier,
        index,
        item,
    })
}

fn differs<'a>(x: &'a Exprs, index: Expr<'a>, other: Expr<'a>) -> Condition<'a> {
    Condition {
        binder: x.fresh("differs"),
        claim: x.call("Unequal", &[x.library("Natural"), index, other]),
    }
}

/// Adds it, unless the same one is there already.
fn condition_among<'a>(conditions: &mut Vec<Condition<'a>>, new: Condition<'a>) -> Condition<'a> {
    if let Some(it) = conditions.iter().copied().find(|it| it.claim == new.claim) {
        return it;
    }
    conditions.push(new);
    new
}

fn provided<'a>(x: &'a Exprs, conditions: &[Condition<'a>], mut claim: Expr<'a>) -> Expr<'a> {
    for it in conditions.iter().rev() {
        claim = x.arrow(it.claim, claim);
    }
    claim
}

fn assuming<'a>(x: &'a Exprs, conditions: &[Condition<'a>], mut proof: Expr<'a>) -> Expr<'a> {
    for it in conditions.iter().rev() {
        proof = x.lambda(it.binder, proof);
    }
    proof
}

impl<'a> Builder<'a> {
    /// The outermost array or slice that a path to the place goes into.
    pub(crate) fn array_around(&self, place: Place<'a>) -> Option<Place<'a>> {
        let (climb, _) = self.climb_to_element(place);
        let link = climb
            .links()
            .iter()
            .rev()
            .find(|it| matches!(it.step, Step::Element(_)))?;
        Some(link.parent)
    }

    /// Whether a change to the place breaks an invariant that goals can't state of every such element. That
    /// is one behind a reference, or one that an element's value doesn't show.
    pub(crate) fn is_kept_by_statement(&self, element: Place<'a>, place: Place<'a>) -> bool {
        let (mut climb, mut is_broken) = (Climb::at(self.function.places(), place), false);
        while climb.top() != element
            && let Some(link) = climb.up()
        {
            let head = self.named_at(link.parent);
            is_broken |= self.has_invariant(head.get());
            let is_reference = link.step == Step::Deref || self.slice_access(head).is_some();
            if is_broken && (is_reference || self.has_constructors(head)) {
                return true;
            }
        }
        false
    }

    /// Whether two ways into a join may have written different elements around this place.
    pub(crate) fn differ_in_elements(
        &self,
        place: Place<'a>,
        one: &State<'a>,
        other: &State<'a>,
    ) -> bool {
        let Some(array) = self.array_around(place) else {
            return false;
        };
        let own = self.term_in(one, array);
        own.is_none() || own != self.term_in(other, array)
    }

    /// There is none unless the way has its variable, and knows each variant on the way to it.
    fn term_in(&self, way: &State<'a>, place: Place<'a>) -> Option<Expr<'a>> {
        let places = self.function.places();
        for link in Climb::to_variable(places, place).links() {
            if let Some((variant, _)) = field_of(link.step)
                && self.has_constructors(self.named_at(link.parent))
                && way.variant_at(link.parent)?.variant != variant
            {
                return None;
            }
        }
        if !way.binding(places.root(place))?.has_value {
            return None;
        }
        Some(self.value_in(way, place).typed.term)
    }

    fn written_invariant(&self, ty: &Type<'a>) -> Expr<'a> {
        self.exprs.as_written(self.part_of_type(ty, "invariant"))
    }

    /// The outermost comes first.
    fn levels(&mut self, owner: Place<'a>) -> Vec<Level<'a>> {
        let (x, ty, (climb, _)) = (
            self.exprs,
            self.type_of(owner),
            self.climb_to_element(owner),
        );
        let (mut inner, mut fields, mut levels) = (
            self.written_invariant(&ty),
            Vec::new(),
            Vec::new(),
        );
        for link in climb.links() {
            match link.step {
                Step::Field(index) => fields.push((link.parent, index)),
                Step::Element(_) => {
                    let element = self.type_of(link.place);
                    fields.reverse();
                    let level = Level {
                        element: *link,
                        fields: std::mem::take(&mut fields),
                        value_type: self.value_type(&element),
                        inner,
                    };
                    inner = self.about("EachItem", &level, &[]);
                    levels.push(level);
                }
                Step::Deref | Step::Payload { .. } => break,
            }
        }
        levels.reverse();
        levels
    }

    fn holds_of(&self, level: &Level<'a>, item: Expr<'a>) -> Expr<'a> {
        self.exprs
            .apply(level.inner, &[self.past_fields(level, item)])
    }

    fn past_fields(&self, level: &Level<'a>, item: Expr<'a>) -> Expr<'a> {
        let mut part = Typed::fixed(item);
        for (whole, index) in &level.fields {
            part = self.struct_field(*whole, part, *index);
        }
        part.term
    }

    /// A definition or a lemma that first takes an element's type, and what has to hold of one.
    fn about(&self, name: &str, level: &Level<'a>, arguments: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        let holds = x.function(&["item"], self.holds_of(level, x.the("item")));
        x.apply(x.call(name, &[level.value_type, holds]), arguments)
    }

    /// Takes a step about every element. It gives the claim, and the lemma applied to the array's model.
    fn step_in_each(
        &mut self,
        is_goal: bool,
        owner: Place<'a>,
        levels: &[Level<'a>],
    ) -> Result<(Typed<'a>, Expr<'a>), Unsupported> {
        let (x, ty) = (self.exprs, self.type_of(owner));
        let (step, lemma) = if is_goal {
            ("restore_in_each", "from_items")
        } else {
            ("recall_in_each", "to_items")
        };
        self.note_opened(&ty);
        let valid = x.function(
            &["model"],
            x.apply(
                self.part_of_type(&ty, "invariant"),
                &[self.decode(&self.at_static(&ty), x.the("model"))],
            ),
        );

        // From the inside out, so the way in is reversed.
        let (mut array, mut claim, mut outward) = (owner, x.unit(), Vec::new());
        let mut converts = None;
        let mut inward = x.list(&[]);
        for level in levels.iter().rev() {
            let mut part = x.the("model");
            for (whole, index) in &level.fields {
                self.field_step(*whole, 0, *index)?;
                part = field_model(x, part, *index);
            }
            for (_, index) in level.fields.iter().rev() {
                outward.push(x.call("its_field", &[x.number(*index)]));
            }
            let mut way = outward.clone();
            way.reverse();
            inward = x.list(&way);
            outward.push(x.library("each_one"));

            let element = self.type_of(level.element.place);
            let each = match converts {
                Some(inner) => x.function(&["model"], x.apply(inner, &[part])),
                None if is_goal => x.function(&["model", "holds"], x.lifted(x.the("holds"))),
                None => x.function(&["model", "holds"], x.lowered(x.the("holds"))),
            };
            let throughout = x.call("Throughout", &[inward, valid]);
            converts = Some(self.about(
                lemma,
                level,
                &[self.decoder(&element), x.ends(), throughout, each],
            ));
            (array, claim) = (level.element.parent, self.about("EachItem", level, &[]));
        }

        let is_slice = self.slice_access(self.named_at(array)).is_some();
        let (number, found) = (self.type_number(&ty), self.locate(array, 0, false)?);
        self.step(step, &[x.number(number), x.truth(is_slice), found, inward]);
        let all = self.elements_in(array);
        Ok((
            Typed::apply(x, claim, &[all.typed]),
            x.apply(self.found(converts, Flaw::IllTyped)?, &[all.model]),
        ))
    }

    /// Just before it is first broken, goals get the invariant of every element.
    pub(crate) fn recall_in_each(&mut self, owner: Place<'a>) -> Result<(), Unsupported> {
        let (x, levels) = (self.exprs, self.levels(owner));
        let (claim, converts) = self.step_in_each(false, owner, &levels)?;
        let fact = self.assume("invariants");
        if !self.is_known(claim.term) {
            let entry = self.begin_entry(&format!("invariants_in-{}", self.place_name(owner)));
            self.add_fact(entry, "", claim, x.apply(converts, &[fact]));
        }
        for level in &levels {
            self.note_unwritten(level, level.element.place, owner);
        }
        Ok(())
    }

    /// An element that a statement has just reached has each broken invariant, unless it was written.
    pub(crate) fn recall_unless_written(&mut self, element: Place<'a>) {
        for owner in self.state.broken.clone() {
            if !self.contains(element, owner) {
                continue;
            }
            for level in &self.levels(owner) {
                if self.is_like(level.element.place, element) {
                    self.note_unwritten(level, element, owner);
                }
            }
        }
    }

    fn note_unwritten(&mut self, level: &Level<'a>, element: Place<'a>, owner: Place<'a>) {
        if let Some((claim, proof)) = self.if_unwritten(level, element)
            && !self.is_known(claim)
        {
            let entry = self.begin_entry(&format!("invariant_of-{}", self.place_name(owner)));
            self.add_part(entry, "", claim, proof);
        }
    }

    /// The claim and its proof.
    fn if_unwritten(&self, level: &Level<'a>, element: Place<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, it) = (self.exprs, self.reached_at(element)?);
        let (index, item) = (it.index, it.value.typed.term);
        let (mut list, mut is_item) = (it.all.typed.term, self.shows_item(it));
        let mut conditions = Vec::new();
        loop {
            if let Some(each) = self.known_proof(self.about("EachItem", level, &[list])) {
                return Some((
                    provided(x, &conditions, self.holds_of(level, item)),
                    assuming(x, &conditions, x.apply(each, &[index, item, is_item])),
                ));
            }

            let write = last_write(x, list).filter(|write| write.index != index)?;
            let condition = condition_among(&mut conditions, differs(x, index, write.index));
            is_item = x.call(
                "unwritten",
                &[
                    level.value_type,
                    write.earlier,
                    write.index,
                    write.item,
                    index,
                    item,
                    is_item,
                    x.bound(condition.binder),
                ],
            );
            list = write.earlier;
        }
    }

    pub(crate) fn restore_in_each(
        &mut self,
        owner: Place<'a>,
        name: &str,
    ) -> Result<(), Unsupported> {
        let (x, levels) = (self.exprs, self.levels(owner));
        let (claim, converts) = self.step_in_each(true, owner, &levels)?;
        let whole = x.hole();
        self.show(x.apply(converts, &[claim.backward(x, x.at(whole))]));

        let array = self.array_around(owner).unwrap_or(owner);
        let mut pending = Pending::of(Obligation {
            depth: 0,
            value: self.elements_in(array).typed.term,
            conditions: Vec::new(),
            proof: whole,
        });
        self.asked.advice = self.invariant_text(self.named_at(owner), 0);
        while let Some(it) = pending.next() {
            match levels.get(it.depth) {
                Some(level) => pending.enter(self.split_by_writes(level, &it, name)),
                None => {
                    let ty = self.type_of(owner);
                    let holds = x.apply(self.written_invariant(&ty), &[it.value]);
                    x.fill(it.proof, self.ask_provided(name, &it.conditions, holds));
                }
            }
        }
        self.asked.advice = String::new();
        Ok(())
    }

    /// Gives what is left to show of each element that was written, the earliest first.
    fn split_by_writes(
        &mut self,
        level: &Level<'a>,
        whole: &Obligation<'a>,
        name: &str,
    ) -> Vec<Obligation<'a>> {
        let (x, mut list, mut proof) = (self.exprs, whole.value, whole.proof);
        let (mut later, mut parts) = (Vec::new(), Vec::new());
        loop {
            let skipped = x.list(&later);
            if let Some(each) = self.known_proof(self.about("EachItem", level, &[list])) {
                x.fill(
                    proof,
                    self.about("before_writes", level, &[skipped, list, each]),
                );
                break;
            }
            let Some(write) = last_write(x, list) else {
                let others = self.about("EachItemBut", level, &[skipped, list]);
                x.fill(proof, self.ask_provided(name, &whole.conditions, others));
                break;
            };

            let (this, others, mut unless, mut same) = (x.hole(), x.hole(), Vec::new(), None);
            for index in &later {
                let condition = differs(x, write.index, *index);
                unless.push(condition);
                if *index == write.index {
                    same = Some(condition);
                }
            }
            let arguments = [
                skipped,
                write.earlier,
                write.index,
                write.item,
                assuming(x, &unless, x.at(this)),
                x.at(others),
            ];
            x.fill(proof, self.about("after_write", level, &arguments));
            if let Some(it) = same {
                let holds = self.holds_of(level, write.item);
                x.fill(
                    this,
                    x.call("overwritten", &[holds, write.index, x.bound(it.binder)]),
                );
            } else {
                let mut conditions = whole.conditions.clone();
                for it in &unless {
                    condition_among(&mut conditions, *it);
                }
                parts.push(Obligation {
                    depth: whole.depth.saturating_add(1),
                    value: self.past_fields(level, write.item),
                    conditions,
                    proof: this,
                });
            }

            let mut all = vec![write.index];
            all.append(&mut later);
            (later, list, proof) = (all, write.earlier, others);
        }
        parts.reverse();
        parts
    }

    fn ask_provided(
        &mut self,
        name: &str,
        conditions: &[Condition<'a>],
        claim: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let mut answer = self.ask(name, Typed::fixed(provided(x, conditions, claim)));
        for it in conditions {
            answer = x.apply(answer, &[x.bound(it.binder)]);
        }
        answer
    }
}
