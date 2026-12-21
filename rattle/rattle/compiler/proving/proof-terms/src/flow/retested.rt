// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum with a model that is tested more than once, as by a `match` that tries its arms in turn.
//!
//! Its value may not say which variant it is, or what its fields are. So goals get one name for each of
//! those beforehand, and every test speaks of the same names.

use crate::builder::{Builder, State};
use crate::certificate::cuts::tie;
use crate::certificate::known::Entry;
use crate::handles::{Body, Place, Point, Statement, Step};
use crate::ownership::ancestors::{Climb, Link};
use crate::ownership::values::{Typed, Value, field_model, field_of};
use crate::terms::expr::{Expr, Node, count};
use crate::terms::instances::Type;

/// What goals call a part of such an enum, which hasn't changed since it was named.
#[derive(Clone, Copy)]
pub(crate) struct Retested<'a> {
    place: Place<'a>,
    part: Part,
    name: Typed<'a>,
    /// Whether every way here has had a test, which says what the enum is at each position.
    is_tested: bool,
}

#[derive(Clone, Copy)]
enum Part {
    /// That of its variant.
    Position,
    /// It is arbitrary if the enum has another variant.
    Field { variant: u32, index: u32 },
}

/// That a test found what one of the names stands for.
#[derive(Drop)]
pub(crate) struct Finding<'a> {
    pub(crate) name: String,
    pub(crate) claim: Expr<'a>,
    pub(crate) proof: Expr<'a>,
}

impl<'a> State<'a> {
    fn retested_as(&self, term: Expr<'a>) -> Option<Typed<'a>> {
        for it in &self.retested {
            if it.name.term == term {
                return Some(it.name);
            }
        }
        None
    }

    pub(crate) fn is_retested(&self, place: Place<'a>) -> bool {
        for it in &self.retested {
            if self.indices.is_same(it.place, place) {
                return true;
            }
        }
        false
    }

    pub(crate) fn forget_retested(&mut self, changed: Place<'a>) {
        let indices = &self.indices;
        self.retested
            .retain(|it| !indices.contains(changed, it.place));
    }

    /// Keeps those that another way into a join has too.
    pub(crate) fn widen_retested(&mut self, other: &State<'a>) {
        self.retested
            .retain(|it| other.retested_as(it.name.term).is_some());
        for mut it in std::mem::take(&mut self.retested) {
            it.is_tested &= other.tested_position(it.place).is_some();
            self.retested.push(it);
        }
    }

    /// The name of its variant's position, if a later test need only narrow that down.
    pub(crate) fn tested_position(&self, place: Place<'a>) -> Option<Typed<'a>> {
        for it in &self.retested {
            if it.is_tested
                && matches!(it.part, Part::Position)
                && self.indices.is_same(it.place, place)
            {
                return Some(it.name);
            }
        }
        None
    }

    pub(crate) fn note_tested(&mut self, place: Place<'a>) {
        for mut it in std::mem::take(&mut self.retested) {
            it.is_tested |= self.indices.is_same(it.place, place);
            self.retested.push(it);
        }
    }
}

impl<'a> Builder<'a> {
    /// Before the ways through the current statement part, so that they all have the names.
    pub(crate) fn name_retested(&mut self) {
        let here = self.walk.point;
        for &place in &self.modeled_enums_in(here.whole()) {
            if !self.state.is_retested(place)
                && let Some(model) = self.untested_model(place)
                && self.is_tested_again(place, here)
            {
                self.name_parts(place, model);
            }
        }
    }

    /// Those that it tests.
    fn modeled_enums_in(&self, body: Body<'a>) -> Vec<Place<'a>> {
        let mut places = Vec::new();
        for point in body.points() {
            if let Statement::Switch(place, ..) = self.function.statement(point)
                && self.has_model(self.named_at(place))
                && !places.contains(&place)
            {
                places.push(place);
            }
        }
        places
    }

    fn is_test_of(&self, place: Place<'a>, point: Point<'a>) -> bool {
        match self.function.statement(point) {
            Statement::Switch(tested, ..) => self.state.indices.is_same(tested, place),
            _ => false,
        }
    }

    /// After the statement, or inside it if it is a test itself.
    fn is_tested_again(&self, place: Place<'a>, here: Point<'a>) -> bool {
        let is_test = self.is_test_of(place, here);
        for later in self.function.body().points() {
            if later.index() > here.index()
                && (is_test || !here.whole().has(later))
                && self.is_test_of(place, later)
                && !self.are_in_different_arms(here, later)
            {
                return true;
            }
        }
        false
    }

    fn are_in_different_arms(&self, first: Point<'a>, second: Point<'a>) -> bool {
        for outer in first.earlier().points() {
            if outer.whole().has(second) {
                for arm in &self.arms_at(outer) {
                    if arm.has(first) && !arm.has(second) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn arms_at(&self, point: Point<'a>) -> Vec<Body<'a>> {
        match self.function.statement(point) {
            Statement::Branch(_, on_true, on_false) => vec![on_true, on_false],
            Statement::Switch(_, arms, otherwise) => {
                let mut bodies = vec![otherwise];
                for arm in &self.function.arms(arms) {
                    bodies.push(arm.body());
                }
                bodies
            }
            _ => Vec::new(),
        }
    }

    /// Nothing around it needs to have been tested, except an element whose index isn't a literal.
    fn untested_model(&self, place: Place<'a>) -> Option<Expr<'a>> {
        let places = self.function.places();
        let variable = self.state.binding(places.root(place))?;
        if !variable.has_value {
            return None;
        }

        let (climb, mut model) = (Climb::to_variable(places, place), variable.value.model);
        for link in climb.links().iter().rev() {
            model = if let Some((_, index)) = field_of(link.step) {
                field_model(self.exprs, model, index)
            } else if link.step == Step::Deref {
                let typed = Typed::fixed(model);
                self.part_of(&self.state, Value { model, typed }, link.parent, link.step)
                    .model
            } else {
                self.element_model(model, *link)?
            };
        }
        Some(model)
    }

    fn element_model(&self, outer: Expr<'a>, link: Link<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        if let Step::Element(index) = link.step
            && let Some(literal) = self.state.indices.literal(index)
        {
            let all = match self.slice_access(self.named_at(link.parent)) {
                Some(true) => x.call("mut_now", &[outer]),
                _ => outer,
            };
            return Some(x.call("field_model", &[x.add(Node::Number(literal)), all]));
        }
        Some(self.state.matched_at(link.place)?.value.model)
    }

    /// Only the fields that the function uses.
    fn parts_to_name(&self, place: Place<'a>) -> Vec<Part> {
        let mut parts = vec![Part::Position];
        for variant in 0..count(self.variant_count(place)) {
            for index in 0..count(self.field_count(place, variant)) {
                if self.field_place(place, variant, index).is_some() {
                    parts.push(Part::Field { variant, index });
                }
            }
        }
        parts
    }

    fn name_parts(&mut self, place: Place<'a>, whole: Expr<'a>) {
        let entry = self.begin_entry(&format!("variant_of-{}", self.place_name(place)));
        for &part in &self.parts_to_name(place) {
            self.name_part(entry, place, part, whole);
        }
    }

    fn name_part(&mut self, entry: Entry<'a>, place: Place<'a>, part: Part, whole: Expr<'a>) {
        let (ty, model) = (
            self.retested_type(place, part),
            self.retested_model(whole, part),
        );
        let name = self
            .add_unknown(entry, &self.retested_name(place, part), &ty, model)
            .typed;
        self.state.retested.push(Retested {
            place,
            part,
            name,
            is_tested: false,
        });
    }

    fn retested_name(&self, place: Place<'a>, part: Part) -> String {
        let Part::Field { variant, index } = part else {
            return String::from("position");
        };
        let field = self.field_name(place, variant, index);
        format!("{}-{field}", self.variant_name(place, variant))
    }

    fn retested_type(&mut self, place: Place<'a>, part: Part) -> Type<'a> {
        let Part::Field { variant, index } = part else {
            return self.tag_type();
        };
        let whole = self.type_of(place);
        self.field_type(&whole, variant, index)
    }

    fn retested_model(&self, whole: Expr<'a>, part: Part) -> Expr<'a> {
        let x = self.exprs;
        match part {
            Part::Position => x.call("number", &[x.call("variant_number", &[whole])]),
            Part::Field { index, .. } => field_model(x, whole, index),
        }
    }

    // Tests

    /// `fact` says that the model is this variant, and `fields` are what its arm calls the fields.
    pub(crate) fn findings(
        &mut self,
        place: Place<'a>,
        found: u32,
        fields: &[Typed<'a>],
        fact: Expr<'a>,
    ) -> Vec<Finding<'a>> {
        let (x, mut all) = (self.exprs, Vec::new());
        for &it in &self.state.retested.clone() {
            if !self.state.indices.is_same(it.place, place) {
                continue;
            }
            let is_named = x.call("equal_back", &[x.along(it.name.path)]);
            match it.part {
                Part::Position => {
                    let is_found = x.along(x.call("variant_number", &[x.on(fact)]));
                    let proof = x.call("equal_in_turn", &[is_named, is_found]);
                    all.push(self.finding(it, Typed::fixed(x.number(found)), proof));
                }
                Part::Field { variant, index } => {
                    if variant == found
                        && let Some(field) = fields.get(index as usize)
                    {
                        all.push(self.finding(it, *field, is_named));
                    }
                }
            }
        }
        all
    }

    fn finding(&mut self, it: Retested<'a>, value: Typed<'a>, proof: Expr<'a>) -> Finding<'a> {
        let ty = self.retested_type(it.place, it.part);
        let claim = self.equation(self.value_type(&ty), Typed::fixed(it.name.term), value);
        Finding {
            name: format!("{}-is", self.retested_name(it.place, it.part)),
            claim: claim.term,
            proof: claim.forward(self.exprs, proof),
        }
    }

    /// Those in an element that goals no longer have.
    pub(crate) fn forget_unmatched_retested(&mut self) {
        let mut kept = Vec::new();
        for it in &self.state.retested {
            if self.untested_model(it.place).is_some() {
                kept.push(*it);
            }
        }
        self.state.retested = kept;
    }

    // Cuts

    pub(crate) fn restate_retested(&mut self, ties: &mut Vec<Expr<'a>>) {
        let x = self.exprs;
        for it in std::mem::take(&mut self.state.retested) {
            if let Some(whole) = self.untested_model(it.place) {
                let ty = self.retested_type(it.place, it.part);
                let decoded = self.decode(&ty, self.retested_model(whole, it.part));
                let term = it.name.term;
                let path = x.on(tie(x, self.value_type(&ty), decoded, term, ties));
                self.state.retested.push(Retested {
                    place: it.place,
                    part: it.part,
                    name: Typed { term, path },
                    is_tested: it.is_tested,
                });
            }
        }
    }

    pub(crate) fn arrive_retested(&self, target: &State<'a>, ties: &mut Vec<Expr<'a>>) {
        for wanted in &target.retested {
            ties.push(match self.state.retested_as(wanted.name.term) {
                Some(found) => self.exprs.along(found.path),
                None => self
                    .lost("a variant that one of the paths to here doesn't know")
                    .term,
            });
        }
    }
}
