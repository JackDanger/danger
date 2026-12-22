// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A statement's path goes through an element as it does through a field.
//!
//! Some elements get a reference in a scratch local instead, which the statement then gives up: those that
//! can only be read, and those with an invariant that the statement has to keep.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::steps::Rule;
use crate::handles::{Operand, Place, Rvalue, Statement, Step, Variable};
use crate::ownership::ancestors::Climb;
use crate::ownership::each::last_write;
use crate::ownership::matched::Matched;
use crate::ownership::patterns::Position;
use crate::ownership::places::{COUNT, CURSOR, FIRST_ELEMENT};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, count, plus};
use crate::terms::forms::{Borrowed, Form, lang_of};
use crate::terms::instances::{Instance, Type};
use crate::terms::refusals::Flaw;
use types::{Access, Head, LangItem};

/// One that the current statement has reached.
#[derive(Clone, Drop)]
pub(crate) struct Element<'a> {
    pub(crate) place: Place<'a>,
    pub(crate) local: u32,
    /// With none, the local has only its address.
    pub(crate) reference: Option<Type<'a>>,
    pub(crate) borrowed: Borrowed<'a>,
    pub(crate) value: Value<'a>,

    /// Its array or slice.
    pub(crate) parent: Place<'a>,
    pub(crate) all: Value<'a>,
    /// As a goal has it.
    pub(crate) index: Expr<'a>,
    /// That the index is below the model's length.
    inside: Expr<'a>,
    /// Its `HasElement`.
    is_there: Expr<'a>,
    /// A `&mut`'s ghost name.
    name: Option<Expr<'a>>,
    /// The equation for its last value, once it has been released.
    ended: Option<Expr<'a>>,
}

#[derive(Clone, Copy)]
struct Lending<'a> {
    /// A path needs none.
    access: Option<Access>,
    region: Expr<'a>,
}

impl<'a> Builder<'a> {
    pub(crate) fn reached_at(&self, place: Place<'a>) -> Option<&Element<'a>> {
        self.walk.elements.iter().find(|it| it.place == place)
    }

    /// One that has a reference.
    pub(crate) fn element_at(&self, place: Place<'a>) -> Option<Element<'a>> {
        self.reached_at(place)
            .filter(|it| it.reference.is_some())
            .cloned()
    }

    /// The last one on the way to the place.
    pub(crate) fn element_above(&self, place: Place<'a>) -> Option<Element<'a>> {
        let (_, element) = self.climb_to_element(place);
        element
    }

    /// With no element on the way, it ends at the variable.
    pub(crate) fn climb_to_element(&self, place: Place<'a>) -> (Climb<'a>, Option<Element<'a>>) {
        let mut climb = Climb::at(self.function.places(), place);
        loop {
            let element = self.element_at(climb.top());
            if element.is_some() || climb.up().is_none() {
                return (climb, element);
            }
        }
    }

    pub(crate) fn statement_key(&self) -> Expr<'a> {
        self.exprs.number(plus(
            plus(self.first_local_key(), count(self.derivation.steps().len())),
            1,
        ))
    }

    /// Takes the steps for each element on the way to the statement's place.
    pub(crate) fn open_elements(
        &mut self,
        statement: Statement<'a>,
        rule: &Rule<'a>,
    ) -> Result<(), Unsupported> {
        match (statement, rule) {
            (
                Statement::Assign(_, Rvalue::Read(place) | Rvalue::VariantOf(place))
                | Statement::Switch(place, ..),
                _,
            ) => self.open_above(place, false, None),
            (Statement::Write(place, _) | Statement::Replace(place, ..), _) => self.open_above(
                place, true, None,
            ),
            (Statement::Assign(_, Rvalue::Borrow(access, place)), _) => self.open_to_lend(
                place,
                access != Access::Shared,
                rule,
            ),
            (Statement::Assign(_, Rvalue::Reborrow(place)), _) if !self.is_wide_mut(place) =>
                self.open_above(place, false, None),
            (Statement::Assign(variable, Rvalue::Reborrow(place)), _) => {
                let is_mut = self.is_wide_mut(self.function.places().of(variable));
                self.open_to_lend(place, is_mut, rule)
            }
            _ => Ok(()),
        }
    }

    pub(crate) fn is_wide_mut(&self, place: Place<'a>) -> bool {
        matches!(
            lang_of(self.named_at(place)),
            Some(LangItem::MutSlice | LangItem::MutDyn | LangItem::PinDyn)
        )
    }

    fn open_to_lend(
        &mut self,
        place: Place<'a>,
        is_mut: bool,
        rule: &Rule<'a>,
    ) -> Result<(), Unsupported> {
        let Rule::Borrow { lifetimes, .. } = rule else {
            return Ok(());
        };
        let region = self.found(self.regions(lifetimes).first().copied(), Flaw::IllKinded)?;
        self.open_above(place, is_mut, Some(region))
    }

    /// The height of the nearest `&` above the place.
    fn first_shared(&self, climb: &Climb<'a>) -> Option<usize> {
        for (height, link) in climb.links().iter().enumerate() {
            if self.head_of(link.parent) == Head::Reference(Access::Shared)
                || self.slice_access(self.named_at(link.parent)) == Some(false)
            {
                return Some(height);
            }
        }
        None
    }

    /// A borrow has its region.
    fn open_above(
        &mut self,
        place: Place<'a>,
        is_changed: bool,
        loan: Option<Expr<'a>>,
    ) -> Result<(), Unsupported> {
        let climb = Climb::to_variable(self.function.places(), place);
        let copied = self.first_shared(&climb);

        for (height, link) in climb.links().iter().enumerate().rev() {
            let Step::Element(index) = link.step else {
                continue;
            };
            self.free_element_local()?;

            let is_seen = self.slice_access(self.named_at(link.parent)) == Some(false)
                || self.is_behind_shared(link.parent);
            let is_kept = is_changed && self.is_kept_by_statement(link.place, place);
            if is_kept {
                self.free_element(link.place, loan.is_some())?;
            }
            let lending = Lending {
                access: if is_seen {
                    Some(Access::Shared)
                } else if is_kept {
                    Some(Access::Unique)
                } else {
                    None
                },
                region: match (copied, loan) {
                    (Some(below), _) if below < height => self.brief_region(link.parent),
                    (_, Some(region)) => region,
                    _ => self.brief_region(link.parent),
                },
            };
            if lending.access.is_some() && !self.has_element_reference() {
                self.step("begin_lifetime", &[self.statement_key()]);
            }
            self.open_element(link.place, link.parent, index, lending)?;
        }
        Ok(())
    }

    /// Lowering uses two locals in turn, so an element takes over from the one before the last.
    fn free_element_local(&mut self) -> Result<(), Unsupported> {
        let Some(depth) = self.walk.elements.len().checked_sub(2) else {
            return Ok(());
        };
        let Some(earlier) = self
            .walk
            .elements
            .get(depth)
            .filter(|it| it.reference.is_some())
            .cloned()
        else {
            return Ok(());
        };
        let is_still_root = self
            .walk
            .elements
            .last()
            .is_some_and(|it| it.reference.is_none());
        if is_still_root || self.is_broken_inside(earlier.place) {
            return self.unsupported(
                "a change that is two more indices below an element's invariant",
            );
        }

        let ended = self.give_up_element(&earlier);
        if let Some(it) = self.walk.elements.get_mut(depth) {
            it.ended = ended;
        }
        Ok(())
    }

    pub(crate) fn has_element_reference(&self) -> bool {
        self.walk.elements.iter().any(|it| it.reference.is_some())
    }

    /// Before the statement takes a `&mut` to it.
    fn free_element(&mut self, element: Place<'a>, is_borrow: bool) -> Result<(), Unsupported> {
        if is_borrow {
            return self.unsupported(
                "a `&mut` of a field under this kind of invariant in an element; borrow the element first",
            );
        }
        if self.may_be_lent(element) {
            return self.unsupported(
                "a write under this kind of invariant in an element, while one is partly lent",
            );
        }
        self.restore_inside(element, None)
    }

    /// It ends with the statement, or with any reference on the way.
    pub(crate) fn brief_region(&mut self, all: Place<'a>) -> Expr<'a> {
        let (mut next, mut keys) = (Some(all), vec![self.statement_key()]);
        while let Some(place) = next {
            let ty = self.type_of(place);
            if let Form::Reference(_, it) | Form::Slice { elements: it, .. } = ty.form()
                && !self.is_receiver(place)
            {
                keys.extend_from_slice(&self.keys_in(it.lifetime));
            }
            next = if let Some((parent, _)) = self.function.places().split(place) {
                Some(parent)
            } else {
                None
            };
        }
        self.exprs.list(&keys)
    }

    /// Of an array or a slice.
    pub(crate) fn elements_in(&self, all: Place<'a>) -> Value<'a> {
        let (x, outer) = (self.exprs, self.value_at(all));
        match self.slice_access(self.named_at(all)) {
            Some(true) => Value {
                model: x.call("mut_now", &[outer.model]),
                typed: outer.typed.field(x, "old"),
            },
            Some(false) => Value {
                model: outer.model,
                typed: outer.typed.field(x, "now"),
            },
            None => outer,
        }
    }

    fn open_element(
        &mut self,
        place: Place<'a>,
        parent: Place<'a>,
        index: Variable<'a>,
        loan: Lending<'a>,
    ) -> Result<(), Unsupported> {
        let (x, ty, whole) = (self.exprs, self.type_of(place), self.type_of(parent));
        let written = match whole.form() {
            Form::Slice { .. } => None,
            _ => Some(self.array(&whole)?.1.clone()),
        };
        let is_mut = loan.access == Some(Access::Unique);
        let held = self.value_of(&self.state, index).typed;
        let (number, position) = (held.term, Typed::fixed(held.term));

        let reference = match loan.access {
            Some(access) => Some(Instance::reference(access, loan.region, &ty)),
            None => None,
        };
        let length = match &written {
            Some(length) => self.checked_length(length)?,
            None => x.call("fixed_length", &[x.number(0)]),
        };
        let local = plus(
            self.scratch(FIRST_ELEMENT),
            count(self.walk.elements.len() % 2),
        );
        if is_mut {
            self.break_above(parent)?;
        }
        if let Some(shared) = &reference
            && !is_mut
        {
            let (source, kind) = (self.seen_elements((parent, &ty))?, self.kind(shared));
            self.step(
                "reach_element",
                &[x.number(local), kind, self.local(index), length, source],
            );
        } else {
            let (found, count) = match &written {
                Some(_) => (self.reach(parent, 0)?, x.call("some", &[length])),
                None => (self.reach_slice(parent)?, x.library("none")),
            };
            self.step("show_index", &[self.local(index), count, found]);
            let mut binding = self.binding(index);
            binding.value = Value {
                model: x.call("number", &[number]),
                typed: position,
            };
            self.rebind(&binding);
        }
        self.show(number);
        self.show(x.along(held.path));

        // Goals may have had no value for it until that step opened the structs above it.
        let all = self.elements_in(parent);
        let (decoder, name) = (self.decoder(&ty), self.place_name(parent));
        let limit = match &written {
            Some(length) => Typed::fixed(self.constant(length)),
            None => self.length_of(&ty, all.typed),
        };
        let bounds = Typed::apply(x, x.library("Less"), &[position, limit]);
        let matched = self.state.matched_at(place);
        let tested = self.tested_position(number, limit.term);
        let goal = match matched {
            Some(it) => bounds.backward(x, it.is_in_bounds),
            None if let Some(it) = tested => bounds.backward(x, it.is_inside),
            None if let Some(is_below) = self.known_below(index, limit.term) => bounds.backward(
                x, is_below,
            ),
            None if let Some(answer) = self.earlier_answer(bounds.term) => bounds.backward(
                x, answer,
            ),
            None => self.ask(&format!("in_bounds-{name}"), bounds),
        };
        self.show(if written.is_none() {
            x.call("decoded_length", &[decoder, x.ends(), all.model, goal])
        } else {
            goal
        });

        let inside = self.assume("inside");
        let is_there = x.call(
            "has_element",
            &[decoder, x.ends(), all.model, number, inside],
        );
        let model = x.call("field_model", &[number, all.model]);
        let value = if let Some(it) = matched {
            it.value
        } else if self.is_broken_inside(place)
            && let Some(it) = last_write(x, all.typed.term)
            && it.index == number
        {
            let decoded = self.decode(&ty, model);
            let found = self.is_item(&ty, [all.typed, position, Typed::fixed(decoded)]);
            let is_item = found.forward(x, x.field(is_there, "found"));
            let arguments = [
                self.value_type(&ty),
                it.earlier,
                it.index,
                it.item,
                decoded,
                is_item,
            ];
            let path = x.on(x.call("just_written", &arguments));
            Value {
                model,
                typed: Typed {
                    term: it.item,
                    path,
                },
            }
        } else {
            let found = x.field(is_there, "found");
            self.name_element(&name, &ty, [all.typed, position], (model, found), tested)
        };

        let mut it = Element {
            place,
            local,
            reference,
            borrowed: Borrowed {
                lifetime: loan.region,
                target: ty,
            },
            value,
            parent,
            all,
            index: number,
            inside,
            is_there,
            name: None,
            ended: None,
        };
        if is_mut {
            it.name = Some(self.borrow_element(&it, index)?);
        }
        self.walk.elements.push(it);
        if matched.is_none() && (self.is_testing() || self.carries_variants(place)) {
            self.state.matched.push(Matched {
                place,
                all: parent,
                index: number,
                value,
                bounds: bounds.term,
                is_in_bounds: bounds.forward(x, goal),
            });
        }
        self.recall_variants(place);
        self.recall_unless_written(place);
        Ok(())
    }

    /// `found` says that the model's value is at that index of the list.
    fn name_element(
        &mut self,
        name: &str,
        ty: &Type<'a>,
        [list, index]: [Typed<'a>; 2],
        (model, found): (Expr<'a>, Expr<'a>),
        tested: Option<Position<'a>>,
    ) -> Value<'a> {
        let (x, at) = (self.exprs, [self.value_type(ty), list.term, index.term]);
        let decoded = self.decode(ty, model);
        let is_there = self.is_item(ty, [list, index, Typed::fixed(decoded)]);
        if let Some(typed) = self.earlier_item(at, decoded, is_there.forward(x, found)) {
            return Value { model, typed };
        }

        let entry = self.begin_entry(&format!("element-{name}"));
        let value = self.add_unknown(entry, "value", ty, model);
        let claim = self.is_item(ty, [list, index, value.typed]);
        let is_item = self.add_fact(entry, "is", claim, found);
        if let Some(position) = tested {
            self.note_start(entry, position, at, value.typed.term, is_item);
        }
        value
    }

    /// Of a list, an index and an item.
    fn is_item(&self, ty: &Type<'a>, arguments: [Typed<'a>; 3]) -> Typed<'a> {
        let x = self.exprs;
        Typed::apply(x, x.call("IsItem", &[self.value_type(ty)]), &arguments)
    }

    pub(crate) fn shows_item(&self, it: &Element<'a>) -> Expr<'a> {
        let claim = self.is_item(
            &it.borrowed.target,
            [it.all.typed, Typed::fixed(it.index), it.value.typed],
        );
        claim.forward(self.exprs, self.exprs.field(it.is_there, "found"))
    }

    /// Gives the reference's ghost name.
    fn borrow_element(
        &mut self,
        it: &Element<'a>,
        index: Variable<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut path) = (self.exprs, Vec::new());
        let kind = self.kind(&Instance::reference(
            Access::Unique,
            it.borrowed.lifetime,
            &it.borrowed.target,
        ));
        self.project(it.parent, 0, &mut path)?;
        path.push(self.index_step(it, index));
        let found = self.located_by(it.parent, &path)?;
        self.step(
            "borrow",
            &[x.number(it.local), kind, self.statement_key(), found],
        );
        Ok(self.assume("name"))
    }

    /// As the checker's `Projection`. It shows that the element is there.
    pub(crate) fn index_step(&mut self, it: &Element<'a>, index: Variable<'a>) -> Expr<'a> {
        let x = self.exprs;
        self.show(it.inside);

        let words = match self.slice_access(self.named_at(it.parent)) {
            Some(_) => x.call(
                "some",
                &[x.pair(
                    x.number(self.scratch(COUNT)),
                    x.number(self.scratch(CURSOR)),
                )],
            ),
            None => x.library("none"),
        };
        // A borrow of the element sets the local itself.
        let address = match &it.reference {
            Some(_) => x.library("none"),
            None => x.call("some", &[x.number(it.local)]),
        };
        let element = x.number(self.type_number(&it.borrowed.target));
        x.call("indexed", &[words, self.local(index), element, address])
    }

    /// As the checker's `Elements`.
    fn seen_elements(
        &mut self,
        (all, element): (Place<'a>, &Type<'a>),
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, root) = (self.exprs, self.function.places().root(all));
        let (slice, cursor) = (
            self.slice_access(self.named_at(all)),
            x.number(self.scratch(CURSOR)),
        );
        let length = x.number(self.scratch(COUNT));
        if slice == Some(false) && self.is_whole_local(all) {
            let ty = self.type_of(all);
            let kind = self.kind(&ty);
            self.argument(Operand::Copy(root))?;
            return Ok(x.call("of_slice", &[self.local(root), kind, length, cursor]));
        }
        match slice {
            Some(_) => self.seen_slice((all, element), self.statement_key()),
            None => self.seen_array(all),
        }
    }

    fn outermost_borrowed(&self) -> Option<Place<'a>> {
        for it in &self.walk.elements {
            if it.reference.is_some() {
                return Some(it.place);
            }
        }
        None
    }

    /// After the statement, goals have each array with its element set, and no last value.
    pub(crate) fn close_elements(&mut self) -> Result<(), Unsupported> {
        let (x, had_reference) = (self.exprs, self.has_element_reference());
        if let Some(outermost) = self.outermost_borrowed() {
            self.restore_inside(outermost, None)?;
        }

        while let Some(it) = self.walk.elements.pop() {
            let ended = match it.ended {
                None if it.reference.is_some() => self.give_up_element(&it),
                earlier => earlier,
            };
            if let (Some(name), Some(ended)) = (it.name, ended) {
                self.put_back(&it, x.apply(x.ends(), &[name]), ended);
            } else if self.elements_in(it.parent).typed.term != it.all.typed.term {
                self.forget_variants(it.parent);
            } else if self.state.matched_at(it.place).is_none() {
                self.forget_tests(it.place);
            }
        }
        if had_reference {
            self.step("discard", &[x.number(self.scratch(CURSOR))]);
            self.step("end_lifetime", &[self.statement_key()]);
        }
        Ok(())
    }

    /// Gives the equation for a `&mut`'s last value.
    fn give_up_element(&mut self, it: &Element<'a>) -> Option<Expr<'a>> {
        let local = self.exprs.number(it.local);
        if it.name.is_none() {
            self.step("discard", &[local]);
            return None;
        }
        self.step("release", &[local]);
        Some(self.assume("ended"))
    }

    fn put_back(&mut self, it: &Element<'a>, last: Expr<'a>, ended: Expr<'a>) {
        let (x, ty) = (self.exprs, &it.borrowed.target);
        let typed = self.after_equation(x.along(self.decode(ty, x.on(ended))), it.value.typed);
        self.set_value(
            it.parent,
            self.with_element(it, Value { model: last, typed }),
        );
    }

    /// Its array or slice, once the element has this value.
    pub(crate) fn with_element(&self, it: &Element<'a>, new: Value<'a>) -> Value<'a> {
        let x = self.exprs;
        let all = Typed::apply(
            x,
            x.library("list_with"),
            &[it.all.typed, Typed::fixed(it.index), new.typed],
        );
        let typed = self.after_equation(
            x.apply(x.field(it.is_there, "replaced"), &[new.model]),
            all,
        );
        let model = x.call("elements_with", &[it.index, new.model, it.all.model]);
        let is_as_long = x.apply(x.field(it.is_there, "stays_as_long"), &[new.model]);
        self.with_elements(
            (it.parent, &it.borrowed.target),
            Value { model, typed },
            is_as_long,
        )
    }

    /// The equation ends where the value's path starts.
    pub(crate) fn after_equation(&self, equation: Expr<'a>, value: Typed<'a>) -> Typed<'a> {
        let x = self.exprs;
        Typed {
            term: value.term,
            path: x.on(x.call("equal_in_turn", &[equation, x.along(value.path)])),
        }
    }
}
