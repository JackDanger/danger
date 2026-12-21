// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an item's bounds ask of its callers.

ghost { from Rattle.statements.specs.Slots use least_path };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::callable::method_arguments;
use crate::error::if_supported;
use crate::functions::idle_bounds::{idle_bounds, is_idle, is_lifetime_of};
use crate::names::{logic, quote_id, quote_index};
use crate::scope::{Form, Region, Slot, Sort, TypeSlot, Value};
use crate::terms::{Taken, Terms};
use crate::{Error, Feature, Summaries, is_generic_method};
use antt::Term;
use base::checked;
use types::{FullName, FunctionRef, Head, KindRef, LangItem, Outlives, OwnerRef, TraitRef};

/// One thing that a caller has to show of its generic arguments.
#[derive(Clone, Drop)]
pub enum Constraint<'a> {
    /// The lifetime in this slot does.
    LastsTheCall(Slot),
    /// The second outlives the first.
    OutlivedBy(Region, Region),
    /// The second outlives the meet of the first.
    MeetOutlivedBy(Vec<Region>, Region),
    /// The type in this slot outlives that lifetime, or else the call.
    TypeLives(TypeSlot, Option<Region>),
    /// A witness's `Self` outlives its hidden lifetime.
    SelfOutlives(Value<'a>),
    /// The caller can call the methods of the `dyn` in this slot. This and the next have their parameter's index.
    CanCall(Slot, u32),
    /// The caller has the measure in this slot, which a function pointer's code needs.
    CanCallPointer(Slot),
    /// The const parameter in this slot is below this limit, or with none fits a `usize`.
    Fits(Slot, u32, Option<u64>),
    /// This and the next four are for all of so many lifetimes.
    IsCopy(Value<'a>, u32),
    IsUnpin(Value<'a>, u32),
    IsFnPtr(Value<'a>, u32),
    /// The type is `Sync` if this is true, and otherwise `Send`.
    IsMarked(bool, Value<'a>, u32),
    /// Its MIR type stands for it alone, as a downcast needs.
    IsPlain(Value<'a>, u32),
    /// A witness, and the index of one of its parts.
    Part(Value<'a>, u32),
    Constant(Value<'a>, types::ConstantRef<'a>),
    /// A witness, and one of its methods with its index.
    Method(Value<'a>, u32, FunctionRef<'a>),
    GenericMethod(Value<'a>, u32, FunctionRef<'a>),
    /// A witness, the index of a family that takes types, and a position in `Terms::of_family`.
    FamilyFact(Value<'a>, u32, u32),
    FamilyMethod(Value<'a>, u32, u32),
    /// In a total call, this thread local isn't destroyed.
    FindsAlive(FullName),
}

/// The constraints of the scope's item, in the order that its contract lists them.
pub fn all_constraints<'a>(
    terms: &mut Terms<'a>,
    summaries: &Summaries,
) -> Result<Vec<Constraint<'a>>, Error> {
    let mut constraints = constraints_of(terms)?;
    for local in summaries.asked_by(terms.item.id()) {
        constraints.push(Constraint::FindsAlive(local.clone()));
    }
    Ok(constraints)
}

/// Those that its header gives, which come first.
pub fn constraints_of<'a>(terms: &mut Terms<'a>) -> Result<Vec<Constraint<'a>>, Error> {
    if let Some(only) = terms.reader_constraints() {
        return Ok(only);
    }
    let all = constraints_from(terms, 0, 0)?;
    crate::closures::unused::without_unused(terms, all)
}

/// A trait's method takes a pointer with the default contract, so the item can't have another for that type.
pub(crate) fn check_pointers_in_bounds(terms: &mut Terms<'_>) -> Result<(), Error> {
    if !terms
        .scope
        .slots()
        .iter()
        .any(|slot| slot.sort == Sort::PointerMeasure)
    {
        return Ok(());
    }

    for constraint in &constraints_of(terms)? {
        let Constraint::Method(witness, _, method) = constraint else {
            continue;
        };
        let at = method_arguments(method.item(), terms.scope.bound_of(witness)?.1);

        for ty in method.item().types() {
            if let Head::Function { .. } = ty.head()
                && let Some(pointer) = &if_supported(terms.scope.evaluate(ty, &at))?
                && terms.scope.slot_for(pointer).is_some()
            {
                return Err(Error::Unsupported(Feature::PointerInBound));
            }
        }
    }
    Ok(())
}

/// Leaves out those of the earlier slots and bounds.
pub(crate) fn constraints_from<'a>(
    terms: &mut Terms<'a>,
    first_slot: usize,
    first_bound: usize,
) -> Result<Vec<Constraint<'a>>, Error> {
    let mut constraints = Vec::new();

    let (dangling, idle) = (terms.item.dangling_lifetimes(), idle_bounds(terms)?);
    for slot in terms.scope.slots().iter().skip(first_slot) {
        if is_lifetime_of(slot, &idle) {
            continue;
        }
        if slot.sort == Sort::Lifetime && dangling.iter().any(|lifetime| slot.path == [*lifetime]) {
            continue;
        }
        if matches!(slot.sort, Sort::Lifetime | Sort::HiddenLifetime) {
            constraints.push(Constraint::LastsTheCall(slot.clone()));
        } else if slot.sort == Sort::AnyDyn {
            constraints.push(Constraint::CanCall(slot.clone(), slot.path[0]));
        } else if slot.sort == Sort::Const {
            let index = slot.path[0];
            let limit = terms.const_limit(slot.index, index as usize);
            constraints.push(Constraint::Fits(slot.clone(), index, limit));
        }
    }

    let own = terms.scope.own();
    for outlives in terms.item.generics().outlives() {
        if let Outlives::Lifetime { longer, shorter } = outlives
            && first_slot == 0
            && let KindRef::Function(function) = terms.item.kind()
            && is_of_owner(function, *shorter, *longer)
        {
            constraints.push(Constraint::OutlivedBy(own.region(*shorter)?, own.region(*longer)?));
        }
    }
    if first_slot == 0
        && let KindRef::Function(function) = terms.item.kind()
    {
        for (shorter, longer) in &function.lifetimes_implied_by_impl() {
            if is_of_impl(function, *shorter, *longer) {
                constraints.push(Constraint::OutlivedBy(
                    own.region(*shorter)?,
                    own.region(*longer)?,
                ));
            }
        }
        for (shorter, longer) in terms.type_constraints(function)? {
            constraints.push(Constraint::OutlivedBy(shorter, longer));
        }
        add_joint_bounds(terms, &mut constraints);
    }

    for witness in terms.scope.assumed().into_iter().skip(first_bound) {
        add_constraints(terms, &witness, &mut constraints)?;
        terms.add_family_constraints(&witness, &mut constraints)?;
    }
    constraints.retain(|it| !is_lacking(terms, it));

    for slot in terms.scope.slots().iter().skip(first_slot) {
        if slot.sort == Sort::PointerMeasure {
            constraints.push(Constraint::CanCallPointer(slot.clone()));
        }
    }
    for slot in terms.scope.slots().iter().skip(first_slot) {
        if has_to_live(terms, slot, first_slot > 0) {
            constraints.push(Constraint::TypeLives(
                TypeSlot::new(slot),
                terms.scope.life_of_token(slot.index),
            ));
        }
    }
    Ok(constraints)
}

fn is_lacking<'a>(terms: &Terms<'a>, constraint: &Constraint<'a>) -> bool {
    match constraint {
        Constraint::Method(witness, _, method) | Constraint::GenericMethod(witness, _, method) =>
            terms.lacks(witness, *method),
        _ => false,
    }
}

fn add_joint_bounds<'a>(terms: &Terms<'a>, constraints: &mut Vec<Constraint<'a>>) {
    for (shorter, longer) in terms.scope.joint_lives() {
        constraints.push(Constraint::MeetOutlivedBy(shorter, longer));
    }
}

fn has_to_live(terms: &Terms<'_>, slot: &Slot, is_picked: bool) -> bool
    ensures { IsTrue result → 0 < least_path slot.now.sort }
{
    if is_picked {
        matches!(slot.sort, Sort::Type)
    } else if terms.is_opened(slot.index) {
        false
    } else {
        terms.scope.gives_token(slot)
    }
}

/// One witness's, apart from its families that take types.
pub(crate) fn add_constraints<'a>(
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    constraints: &mut Vec<Constraint<'a>>,
) -> Result<(), Error> {
    let (of, at) = terms.scope.bound_of(witness)?;
    let taken = checked::to_u32(witness.given().len());
    match of.item().lang() {
        // A contract doesn't assume one that is for all lifetimes.
        Some(LangItem::Copy | LangItem::Sync | LangItem::Unpin | LangItem::FnPtr)
            if terms.bound_lifetimes(&at.values[0]) > 0 => {}
        Some(LangItem::Copy) => constraints.push(Constraint::IsCopy(at.values[0].clone(), taken)),
        Some(LangItem::Sync) => constraints.push(Constraint::IsMarked(
            true,
            at.values[0].clone(),
            taken,
        )),
        // A contract doesn't assume `for<'a> &'a T: Send`.
        Some(LangItem::Send) if terms.bound_lifetimes(&at.values[0]) == 0 => {
            constraints.push(Constraint::IsMarked(false, at.values[0].clone(), taken))
        }
        Some(LangItem::Unpin) => constraints.push(Constraint::IsUnpin(at.values[0].clone(), taken)),
        Some(LangItem::FnPtr) => constraints.push(Constraint::IsFnPtr(at.values[0].clone(), taken)),
        Some(LangItem::Spelled) => {
            let subject = terms.scope.part(witness, 0)?;
            // Of a type such as `Vec<T>` or a `dyn` it is false, and the contract would say nothing.
            if !matches!(subject.form(), Form::Variable(slot) if slot.sort != Sort::AnyDyn) {
                return Err(Error::Unsupported(Feature::AnyOfBuiltType));
            }
            constraints.push(Constraint::IsPlain(subject, taken));
            add_table(terms, witness, of, constraints)?
        }
        _ if terms.is_marker(witness)? => {}
        _ => add_table(terms, witness, of, constraints)?,
    }
    Ok(())
}

/// An impl's method has to have its trait's `Callable`. So a bound between its early lifetimes is a
/// constraint, which whoever makes the witness shows.
fn is_of_impl(
    function: FunctionRef<'_>,
    shorter: types::Lifetime,
    longer: types::Lifetime,
) -> bool {
    let late = crate::late_lifetimes(function.item());
    let is_late =
        |lifetime: types::Lifetime| matches!(lifetime, types::Lifetime::Declared(index) if late.contains(&(index as usize)));

    let is_method =
        matches!(function.owner(), OwnerRef::Impl(owner) if owner.implements().is_some());
    is_method && !is_late(shorter) && !is_late(longer)
}

/// The same, or a bound that the trait itself has between its lifetimes, as each of its impls does.
pub fn is_of_owner(
    function: FunctionRef<'_>,
    shorter: types::Lifetime,
    longer: types::Lifetime,
) -> bool {
    let OwnerRef::Trait(owner, _) = function.owner() else {
        return is_of_impl(function, shorter, longer);
    };
    let bound = Outlives::Lifetime { longer, shorter };
    owner.item().generics().outlives().contains(&bound)
}

fn add_table<'a>(
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    of: TraitRef<'a>,
    constraints: &mut Vec<Constraint<'a>>,
) -> Result<(), Error> {
    if crate::is_relied_on(of) {
        constraints.push(Constraint::SelfOutlives(witness.clone()));
    }
    for index in 0..checked::to_u32(of.get().parts().len()) {
        if let Some(family) = terms.scope.family_in(witness, index)? {
            let table = terms.scope.part(witness, index)?;
            add_parts(terms, &table, family.as_trait(), 1, constraints)?;
        }
    }
    add_parts(terms, witness, of, 0, constraints)?;
    for it in of.constants() {
        constraints.push(Constraint::Constant(witness.clone(), it));
    }
    if is_idle(terms, witness)? {
        return Ok(());
    }

    let (left_out, bounded) = (
        terms.unassumed_of(witness),
        terms.method_bounded_by(witness)?,
    );
    for (index, method) in of.methods().iter().enumerate() {
        if !is_generic_method(*method) && !crate::is_among(&left_out, *method) {
            constraints.push(Constraint::Method(witness.clone(), checked::to_u32(index), *method));
        }
    }
    for (index, method) in of.methods().iter().enumerate() {
        if is_generic_method(*method)
            && !matches!(bounded, Some(it) if method.leads_to(it))
            && !crate::is_among(&left_out, *method)
        {
            constraints.push(Constraint::GenericMethod(
                witness.clone(),
                checked::to_u32(index),
                *method,
            ));
        }
    }
    Ok(())
}

fn add_parts<'a>(
    terms: &mut Terms<'a>,
    witness: &Value<'a>,
    of: TraitRef<'a>,
    first: u32,
    constraints: &mut Vec<Constraint<'a>>,
) -> Result<(), Error> {
    for index in first..checked::to_u32(of.get().parts().len()) {
        let part = terms.scope.part(witness, index)?;
        if !terms.is_marker(&part)? && !of.leaves_out(index as usize) {
            constraints.push(Constraint::Part(witness.clone(), index));
        }
    }
    Ok(())
}

impl<'a> Terms<'a> {
    /// How many the type in this slot takes.
    pub fn lifetimes_of_type(&self, slot: &Slot) -> u32 {
        match &self.scope.type_by_lifetimes(slot) {
            Some(ty) => checked::to_u32(ty.given().len()),
            None => 0,
        }
    }

    /// That the type in this slot outlives that lifetime, or else the call.
    pub(crate) fn type_lives(&mut self, slot: &Slot, life: Option<Region>) -> Result<Term, Error> {
        let source = match &self.scope.type_by_lifetimes(slot) {
            Some(ty) => self.source(ty)?,
            None => self.variable(slot),
        };
        let token = logic("lasts_the_call").apply(logic("life_in").apply(Term::project(
            source, "name",
        )));
        self.throughout(life, token)
    }

    fn throughout(&self, life: Option<Region>, token: Term) -> Result<Term, Error> {
        Ok(match life {
            Some(region) => logic("relaxed")
                .apply(logic("throughout").apply(self.lifetime(region)?))
                .apply(token),
            None => token,
        })
    }

    /// How many lifetimes it is for all of.
    pub fn lifetimes_taken(&self, constraint: &Constraint<'a>) -> u32 {
        match constraint {
            Constraint::TypeLives(it, _) => self.lifetimes_of_type(&it.slot),
            Constraint::Part(witness, _)
            | Constraint::Constant(witness, _)
            | Constraint::Method(witness, ..)
            | Constraint::GenericMethod(witness, ..) => checked::to_u32(witness.given().len()),
            Constraint::IsCopy(_, taken)
            | Constraint::IsMarked(_, _, taken)
            | Constraint::IsPlain(_, taken)
            | Constraint::IsFnPtr(_, taken)
            | Constraint::IsUnpin(_, taken) => *taken,
            _ => 0,
        }
    }

    /// The logic's `Constraint`. `depth` is how many variables are in scope.
    pub fn constraint(
        &mut self,
        summaries: &Summaries,
        constraint: &Constraint<'a>,
        depth: usize,
    ) -> Result<Term, Error> {
        let taken = self.lifetimes_taken(constraint);
        if taken == 0 {
            return self.one_constraint(summaries, constraint, depth);
        }

        self.taken = Taken::Local(depth);
        let each = match constraint {
            Constraint::TypeLives(it, _) => self.type_lives(&it.slot, None),
            _ => self.one_constraint(summaries, constraint, depth.saturating_add(1)),
        };
        self.taken = Taken::Nowhere;

        let all = logic("for_lifetimes")
            .apply(quote_index(taken))
            .apply(Term::lambda("arguments", each?));
        match constraint {
            Constraint::TypeLives(_, life) => self.throughout(*life, all),
            Constraint::Method(witness, ..) | Constraint::GenericMethod(witness, ..) => {
                self.with_span(witness, all)
            }
            _ => Ok(all),
        }
    }

    fn one_constraint(
        &mut self,
        summaries: &Summaries,
        constraint: &Constraint<'a>,
        depth: usize,
    ) -> Result<Term, Error> {
        let (witness, for_any) = match constraint {
            Constraint::GenericMethod(witness, index, method) => (
                witness,
                self.generic_method(summaries, witness, (*index, *method), depth)?,
            ),
            Constraint::FamilyMethod(witness, index, position) => (
                witness,
                self.family_constraint(witness, *index, *position, depth)?,
            ),
            Constraint::FamilyFact(witness, index, position) => {
                return self.family_constraint(witness, *index, *position, depth);
            }
            _ => return self.plain_constraint(summaries, constraint, depth),
        };
        self.relax(witness, for_any)
    }

    pub(crate) fn plain_constraint(
        &mut self,
        summaries: &Summaries,
        constraint: &Constraint<'a>,
        depth: usize,
    ) -> Result<Term, Error> {
        Ok(match constraint {
            Constraint::GenericMethod(..)
            | Constraint::FamilyFact(..)
            | Constraint::FamilyMethod(..) => {
                return Err(Error::Unsupported(Feature::BoundOfGenericMember));
            }
            Constraint::LastsTheCall(slot) if self.lasting_region(slot) == Region::Static => logic(
                "lasts_the_call",
            ).apply(logic("nil")),
            Constraint::LastsTheCall(slot) => logic("lasts_the_call").apply(self.variable(slot)),
            Constraint::OutlivedBy(shorter, longer) => logic("outlived_by")
                .apply(self.lifetime(*shorter)?)
                .apply(self.lifetime(*longer)?),
            Constraint::MeetOutlivedBy(shorter, longer) => logic("outlived_by")
                .apply(self.meet(shorter)?)
                .apply(self.lifetime(*longer)?),
            Constraint::TypeLives(it, life) => self.type_lives(&it.slot, *life)?,
            Constraint::SelfOutlives(witness) => {
                let subject = self.scope.part(witness, 0)?;
                self.regions = (depth, 0);
                let name = Term::project(self.source(&subject)?, "name");
                logic("outlived_by")
                    .apply(self.hidden_lifetime(witness)?)
                    .apply(logic("life_of").apply(Term::let_in("_", logic("no_regions"), name)))
            }
            Constraint::FindsAlive(local) => logic("finds_alive").apply(crate::stage_of(local)),
            Constraint::CanCallPointer(slot) => logic("can_call_pointer").apply(self.variable(
                slot,
            )),
            Constraint::CanCall(slot, _) => logic("can_call").apply(self.variable(slot)),
            Constraint::Fits(slot, _, Some(limit)) => logic("constant_below")
                .apply(Term::Number(*limit))
                .apply(self.variable(slot)),
            Constraint::Fits(slot, _, None) => logic("is_usize")
                .apply(Term::Local(self.declarations))
                .apply(self.variable(slot)),
            Constraint::IsPlain(ty, _) if self.bound_lifetimes(ty) > 0 => {
                return Err(Error::Unsupported(Feature::HigherRankedMarker));
            }
            Constraint::IsCopy(ty, _) => logic("is_copy").apply(Term::project(
                self.source(ty)?,
                "name",
            )),
            Constraint::IsUnpin(ty, _) => logic("is_unpin").apply(Term::project(
                self.source(ty)?,
                "name",
            )),
            Constraint::IsFnPtr(ty, _) => logic("is_fn_ptr").apply(Term::project(
                self.source(ty)?,
                "name",
            )),
            Constraint::IsMarked(is_sync, ty, _) => logic(if *is_sync {
                "has_sync"
            } else {
                "has_send"
            }).apply(Term::project(self.source(ty)?, "name")),
            Constraint::IsPlain(ty, _) => logic("is_plain").apply(Term::project(
                self.source(ty)?,
                "name",
            )),
            Constraint::Part(witness, index) => {
                let part = self.scope.part(witness, *index)?;

                // MIR's type doesn't depend on a bound's lifetimes.
                self.regions = (depth, 0);
                let concrete = Term::let_in("_", logic("no_regions"), self.concrete(&part)?);
                logic("part_is")
                    .apply(self.concrete(witness)?)
                    .apply(quote_index(self.scope.part_in_mir(witness, *index)))
                    .apply(concrete)
            }
            Constraint::Constant(witness, it) => self.constant_constraint(witness, *it, depth)?,
            Constraint::Method(witness, index, method) => {
                let (of, at) = self.scope.bound_of(witness)?;
                let at = method_arguments(method.item(), at);
                let rule = self.own_rule(witness, *index)?;
                let head = if rule.is_some() {
                    "method_changes"
                } else {
                    "method_is"
                };
                let mut constraint = logic(head)
                    .apply(self.concrete(witness)?)
                    .apply(quote_id(of.id()))
                    .apply(quote_index(*index));
                constraint = constraint.apply(self.callable(summaries, *method, &at, depth)?);
                if let Some(rule) = rule {
                    let library = summaries.required(method.id())?.library();
                    let change = self.apply_to_signature(
                        logic("changes_by"),
                        library,
                        *method,
                        &at,
                        depth,
                    )?;
                    constraint = constraint.apply(Term::project(rule, "is_given")).apply(
                        change.apply(Term::lambda("κ", self.rule_of(witness, *index)?)),
                    );
                }
                self.relax(witness, constraint)?
            }
        })
    }
}
