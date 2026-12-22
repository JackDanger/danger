// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that a body gets by opening `dyn`s. Each one's slots stand for the fields of one variable, the
//! logic's `OpenedType`. No statement mentions them.

use super::awaited::OpenedFuture;
use super::{Arguments, Form, Level, Scope, Sort, TypeSlot, Value};
use crate::callable::Constraint;
use crate::code::{Promise, hiding_of, open_types_of, promises_of};
use crate::names::{logic, quote_bool, quote_index};
use crate::terms::Terms;
use crate::traits::object_traits::has_clauses;
use crate::{Error, Feature, Flaw, Summaries};
use antt::Term;
use base::{Name, checked};
use types::{HiddenBound, Hiding, LangItem, PartRef, Route, Subject, TraitRef};

#[derive(Clone, Drop)]
pub(crate) struct Opened<'a> {
    /// The hidden type's, among the body's generics.
    parameter: u32,
    pub(crate) object: Value<'a>,
    /// Whether the body shows that the `dyn`'s tag promises that of each method.
    pub(crate) always_returns: bool,
    first_slot: usize,
    is_seen: bool,
    /// Their slots follow the type's, and the witnesses' follow theirs.
    open_types: Vec<OpenType<'a>>,
    witnesses: Vec<OpenedWitness<'a>>,
    futures: Vec<OpenedFuture<'a>>,
    constraints: Vec<Constraint<'a>>,
}

#[derive(Clone, Drop)]
struct OpenedWitness<'a> {
    bound: HiddenBound<'a>,
    subject: Value<'a>,
    value: Value<'a>,
    path: Vec<u32>,
}

/// An associated type that the `dyn` leaves open.
#[derive(Clone, Drop)]
struct OpenType<'a> {
    witness: usize,
    index: u32,
    slot: TypeSlot,
    value: Value<'a>,
}

pub fn opened_variable(parameter: u32) -> String {
    format!("this-opened-{parameter}")
}

impl<'a> Opened<'a> {
    fn witness(&self, number: usize) -> Result<&OpenedWitness<'a>, Error> {
        self.witnesses
            .iter()
            .find(|it| it.bound.witness == number)
            .ok_or(Error::IllFormed(Flaw::MissingSlot))
    }

    /// The same, or one of a future's families.
    fn numbered(&self, number: usize) -> Result<Value<'a>, Error> {
        for it in &self.futures {
            if it.hidden.first == number {
                return Ok(it.family.clone());
            } else if it.hidden.first.saturating_add(1) == number {
                return Ok(it.bounds.clone());
            }
        }
        Ok(self.witness(number)?.value.clone())
    }

    fn open_type(&self, subject: Subject) -> Option<Value<'a>> {
        for it in &self.open_types {
            if subject
                == (Subject::Associated {
                    witness: it.witness,
                    index: it.index,
                })
            {
                return Some(it.value.clone());
            }
        }
        None
    }

    /// A listed bound's arguments and associated types.
    fn written(&self, route: Route) -> Vec<Value<'a>> {
        match route {
            Route::Listed(position)
                if let Some(bound) = self.object.arguments().values.get(position) => bound
                .others()
                .to_vec(),
            _ => Vec::new(),
        }
    }

    fn type_of(&self, subject: Subject, hidden: &Value<'a>) -> Result<Value<'a>, Error> {
        let found = match subject {
            Subject::Hidden => Some(hidden.clone()),
            _ if let Some(open) = self.open_type(subject) => Some(open),
            Subject::Argument { witness, position } => self
                .written(self.witness(witness)?.bound.route)
                .get(position)
                .cloned(),
            Subject::Associated { witness, index } => associated_type(
                &self.written(self.witness(witness)?.bound.route),
                index as usize,
            ),
        };
        found.ok_or(Error::Unsupported(Feature::Dyn))
    }

    /// Whether a bound is on a type that the `dyn` gives.
    pub(crate) fn is_given(&self, subject: Subject) -> bool {
        subject != Subject::Hidden && self.open_type(subject).is_none()
    }

    fn source(&self, name: Term, tag: Term) -> Term {
        logic("opened_source")
            .apply(name)
            .apply(quote_bool(self.is_seen))
            .apply(tag)
    }

    fn field(&self, name: &str) -> Term {
        Term::project(
            Term::Variable(Name::new(&opened_variable(self.parameter))),
            name,
        )
    }
}

impl<'a> Scope<'a> {
    /// `written` has a listed bound's arguments and associated types.
    fn opened_witness(
        &mut self,
        of: TraitRef<'a>,
        ty: &Value<'a>,
        written: &[Value<'a>],
        levels: Vec<Level>,
    ) -> Value<'a> {
        let mut arguments = Arguments::none();
        arguments.levels = levels;
        arguments.values.push(ty.clone());
        for value in written {
            if !matches!(value.form(), Form::Binding(..)) {
                arguments.values.push(value.clone());
            }
        }
        self.add_node(Form::Assumed(of), arguments, &[])
    }

    fn add_hidden_type(&mut self, name: &str, path: &[u32]) -> Result<(TypeSlot, Value<'a>), Error>
        requires { 0 < length path.now }
    {
        let slot = self.add_slot(name, Sort::Type, path)?;
        let of_type = TypeSlot::new(&slot);
        let value = self.add_node(Form::Variable(slot), Arguments::none(), &[]);
        Ok((of_type, value))
    }

    fn add_open_types(
        &mut self,
        parameter: u32,
        listed: &[Value<'a>],
        hiding: &Hiding<'a>,
    ) -> Result<Vec<OpenType<'a>>, Error> {
        let mut all = Vec::new();
        for &bound in &hiding.bounds {
            if let Route::Listed(position) = bound.route
                && let Some(written) = listed.get(position)
            {
                for &index in &open_types_of(written) {
                    let name = format!("{}-{}-{index}", opened_variable(parameter), bound.witness);
                    let path = [witness_parameter(parameter, position), index];
                    let (slot, value) = self.add_hidden_type(&name, &path)?;
                    all.push(OpenType {
                        witness: bound.witness,
                        index,
                        slot,
                        value,
                    });
                }
            }
        }
        Ok(all)
    }

    fn add_opened_parts(
        &mut self,
        opened: &Opened<'a>,
        hiding: &Hiding<'a>,
        it: &OpenedWitness<'a>,
        ty: &Value<'a>,
    ) -> Result<(), Error> {
        let parts = it.bound.of.parts();
        for (index, part) in parts.iter().enumerate() {
            let value = match (part, hiding.supertrait(it.bound.witness, index)) {
                _ if index == 0 => it.subject.clone(),
                (_, Some(number)) => opened.numbered(number)?,
                (PartRef::Witness(marker), None) => self.opened_witness(
                    marker.of,
                    &it.subject,
                    &[],
                    it.value.arguments().levels_of(marker.ty),
                ),
                _ => opened.type_of(
                    Subject::Associated {
                        witness: it.bound.witness,
                        index: checked::to_u32(index),
                    },
                    ty,
                )?,
            };
            self.add_part(&it.value, value);
        }
        Ok(())
    }
}

fn lists(traits: &[TraitRef<'_>], marker: LangItem) -> bool {
    traits.iter().any(|it| it.item().lang() == Some(marker))
}

fn witness_parameter(parameter: u32, position: usize) -> u32 {
    parameter
        .saturating_add(checked::to_u32(position))
        .saturating_add(1)
}

fn associated_type<'a>(written: &[Value<'a>], part: usize) -> Option<Value<'a>> {
    for value in written {
        if let Form::Binding(index, given) = value.form()
            && *index as usize == part
        {
            return Some(given.clone());
        }
    }
    None
}

impl<'a> Terms<'a> {
    /// Adds a `dyn`'s hidden type and a witness for each of its bounds, as the next parameters.
    pub fn open(&mut self, object: &Value<'a>, always_returns: bool) -> Result<(), Error> {
        let (listed, parameter) = (
            object.arguments().values,
            checked::to_u32(self.scope.own.values.len()),
        );
        let (name, first_slot) = (opened_variable(parameter), self.scope.slots().len());
        let (slot, ty) = self.scope.add_hidden_type(&name, &[parameter])?;
        self.scope.own.values.push(ty.clone());

        let mut traits = Vec::new();
        for bound in &listed {
            let (of, _) = bound.as_bound().ok_or(Error::Unsupported(Feature::Dyn))?;
            let witness = self
                .scope
                .opened_witness(of, &ty, bound.others(), bound.levels().to_vec());
            self.scope.own.values.push(witness);
            traits.push(of);
        }

        let hiding = hiding_of(&listed).ok_or(Error::Unsupported(Feature::Dyn))?;
        let mut opened = Opened {
            parameter,
            object: object.clone(),
            always_returns,
            first_slot,
            is_seen: hiding.is_seen,
            open_types: self.scope.add_open_types(parameter, &listed, &hiding)?,
            witnesses: Vec::new(),
            futures: Vec::new(),
            constraints: Vec::new(),
        };
        for &bound in &hiding.bounds {
            let subject = opened.type_of(bound.subject, &ty)?;
            let (value, path) = match bound.route {
                Route::Listed(position) => {
                    let index = witness_parameter(parameter, position);
                    (self.scope.own.value(index as usize)?, vec![index])
                }
                Route::Supertrait { witness, index } => {
                    let outer = opened.witness(witness)?;
                    let (mut path, mut levels) = (outer.path.clone(), Vec::new());
                    path.push(checked::to_u32(index));
                    if let Some(PartRef::Witness(it)) = outer.bound.of.parts().get(index) {
                        levels = outer.value.arguments().levels_of(it.ty);
                    }
                    (
                        self.scope.opened_witness(bound.of, &subject, &[], levels),
                        path,
                    )
                }
            };
            self.scope
                .add_slot(&format!("{name}-{}", bound.witness), Sort::Witness, &path)?;
            opened.witnesses.push(OpenedWitness {
                bound,
                subject,
                value,
                path,
            });
        }

        for &hidden in &hiding.futures() {
            let outer = opened.witness(hidden.witness)?;
            let future = self
                .scope
                .open_future(hidden, &outer.subject, &outer.value, &outer.path)?;
            opened.futures.push(future);
        }

        let (mut constraints, mut futures) = (Vec::new(), opened.futures.clone());
        if lists(&traits, LangItem::Send) {
            constraints.push(Constraint::IsMarked(false, ty.clone(), 0));
        }
        if lists(&traits, LangItem::Sync) {
            constraints.push(Constraint::IsMarked(true, ty.clone(), 0));
        }
        for it in &opened.witnesses {
            self.scope.add_opened_parts(&opened, &hiding, it, &ty)?;
            for &promise in &promises_of(&hiding, it.bound) {
                constraints.push(match promise {
                    Promise::Type(index) | Promise::Supertrait(index, _) => Constraint::Part(
                        it.value.clone(),
                        checked::to_u32(index),
                    ),
                    Promise::Method(index, method) => Constraint::Method(
                        it.value.clone(),
                        checked::to_u32(index),
                        method,
                    ),
                });
                for future in &mut futures {
                    if future.hidden.witness == it.bound.witness
                        && matches!(promise, Promise::Method(index, _) if index == future.hidden.it.method)
                    {
                        self.scope.add_future_bounds(future, &it.path)?;
                        constraints.append(&mut self.scope.future_constraints(future)?);
                    }
                }
            }
        }
        constraints.push(Constraint::TypeLives(slot, None));
        for it in &opened.open_types {
            constraints.push(Constraint::TypeLives(it.slot.clone(), None));
        }
        opened.constraints = constraints;
        opened.futures = futures;
        self.opened.push(opened);
        Ok(())
    }

    /// In the order that its `dyn` promises them.
    pub fn opened_constraints(&self, parameter: u32) -> Vec<Constraint<'a>> {
        match self.opened.iter().find(|it| it.parameter == parameter) {
            Some(it) => it.constraints.clone(),
            None => Vec::new(),
        }
    }

    /// Whether clauses can tell its values apart.
    pub fn is_seen(&self, parameter: u32) -> bool {
        self.opened
            .iter()
            .any(|it| it.parameter == parameter && it.is_seen)
    }

    /// Whether its promises have clauses that ignore values which goals can tell apart.
    pub fn is_blind(&self, summaries: &Summaries, witness: &Value<'a>) -> bool {
        let Some((it, bound)) = self.find_opened(witness) else {
            return false;
        };
        if !it.is_given(bound.subject) {
            return it.is_seen && !bound.is_seen;
        }
        // `Drop`'s clauses say nothing at its default members.
        bound.of.item().lang() != Some(LangItem::Drop)
            && !matches!(has_clauses(summaries, bound.of), Ok(false))
    }

    /// The hidden type that it is a bound of.
    pub fn opened_by(&self, witness: &Value<'a>) -> Option<u32> {
        match self.find_opened(witness) {
            Some((opened, _)) => Some(opened.parameter),
            None => self.future_opened_by(witness),
        }
    }

    /// The same, for a bound of a future that one of its methods returns.
    pub fn future_opened_by(&self, witness: &Value<'a>) -> Option<u32> {
        for opened in &self.opened {
            for it in &opened.futures {
                if self
                    .scope
                    .parts_of(&it.bounds)
                    .iter()
                    .any(|part| part.is(&witness.general()))
                {
                    return Some(opened.parameter);
                }
            }
        }
        None
    }

    pub(crate) fn find_opened(
        &self,
        witness: &Value<'a>,
    ) -> Option<(&Opened<'a>, HiddenBound<'a>)> {
        for opened in &self.opened {
            for it in &opened.witnesses {
                if it.value.is(witness) {
                    return Some((opened, it.bound));
                }
            }
        }
        None
    }

    /// Whether opening a `dyn` added this slot, so that the function's own contract doesn't have it.
    pub fn is_opened(&self, slot: usize) -> bool {
        self.opened.iter().any(|it| it.first_slot <= slot)
    }

    /// The hidden type that this slot is, or is an open associated type of.
    pub fn opening_of(&self, slot: usize) -> Option<u32> {
        for it in &self.opened {
            if matches!(slot.checked_sub(it.first_slot), Some(position) if position <= it.open_types.len())
            {
                return Some(it.parameter);
            }
        }
        None
    }

    pub(crate) fn opened_slot(&self, index: usize) -> Option<Term> {
        let it = self.opened.iter().rev().find(|it| it.first_slot <= index)?;
        for future in &it.futures {
            if let Some(term) = future.slot(
                index,
                Term::Variable(Name::new(&opened_variable(it.parameter))),
            ) {
                return Some(term);
            }
        }
        let Some(position) = index.checked_sub(it.first_slot.saturating_add(1)) else {
            return Some(it.source(it.field("name"), it.field("tag")));
        };
        if let Some(open) = it.open_types.get(position) {
            let name = logic("open_type")
                .apply(it.field("open_types"))
                .apply(Term::Number(open.witness as u64))
                .apply(quote_index(open.index));
            return Some(it.source(name, logic("no_model")));
        }
        let witness = it
            .witnesses
            .get(position.checked_sub(it.open_types.len())?)?;
        Some(
            it.field("witnesses")
                .apply(Term::Number(witness.bound.witness as u64)),
        )
    }
}
