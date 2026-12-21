// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic associated types. See [`types::Family`].

ghost { from Rattle.traits.specs.Assumptions use HasFound };
ghost { from Rattle.traits.specs.Pending use CanNest, IfNeeds, IsPart };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use AddsNothing, IsIn, IsItem };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };

use crate::bounds::{impl_witness, own_parameters, trait_in};
use crate::impls::implemented;
use crate::matching::{Fit, fit_together};
use crate::proved::Solver;
use crate::solver::Found;
use crate::solver::pending::{Outcome, PartOfImpl, SolvingPart, Wanted};
use crate::{Error, Impls, Progress};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{
    Goal, Head, Item, ItemKind, Items, LangItem, Lifetime, Origin, Parameter, Ty, UnknownKind,
};

impl<'a> Solver<'a> {
    /// `witness` is an `Apply` of the family with this index.
    pub(crate) fn solve_family_part(
        &self,
        inference: &mut Inference,
        witness: Ty,
        outer: Ty,
        family: u32,
        index: u32,
        ty: Ty,
        next: &mut Vec<Goal>,
    ) -> SolvingPart<'a>
        requires outer { Has inference.old.table outer }
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table witness ty }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IfNeeds result (CanNest self.now.items.now inference.new.table) }
    {
        let wanted = Wanted::new(ty, false);

        let part = match inference.head(outer) {
            Head::Unknown(_) => return Outcome::Ready(Progress::Stuck),
            Head::Error => Some(outer),
            // A returned `impl Trait`'s families are unknown, as a parameter's are.
            Head::Impl(id) if !self.items().is_returned_impl(id) => {
                let part = self.part_of_hidden_impl(
                    inference, id, outer, witness, family, index, next,
                );
                return wanted.settle_or_wait(inference, part);
            }
            _ => match self.find_binding(inference, outer, witness, family, next) {
                Found::Witness(binding) => binding_value(inference, binding, witness),
                Found::Unsure => return Outcome::Ready(Progress::Stuck),
                Found::Nothing => self.part_of_assumed(inference, witness, index, next),
            },
        };
        Outcome::Ready(wanted.settle(inference, part))
    }

    fn part_of_hidden_impl(
        &self,
        inference: &mut Inference,
        outer: ItemId,
        owner: Ty,
        witness: Ty,
        family: u32,
        index: u32,
        next: &mut Vec<Goal>,
    ) -> Option<PartOfImpl<'a>>
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table owner witness }
        requires outer { IsItem self.now.items.now outer }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IfSome result (IsPart self.now.items.now inference.new.table) }
    {
        let items = self.items();
        let (trait_id, _) = implemented(items.known(outer))?;
        let item = items.find_known(items.family(trait_id, family)?.impl_in(outer))?;

        let mut arguments = SmallVec::from_slice(inference.children(owner));
        arguments.extend_from_slice(inference.children(witness).get(1..)?);
        if arguments.len() < item.generics().parameters().len() {
            inference.note_flaw();
            return None;
        }

        let Some(value) = item.family_type() else {
            implemented(item)?;
            let hidden = impl_witness(inference, item, arguments.as_slice());
            return self.part_of_impl(inference, item, hidden, arguments, index, next);
        };

        // A witness that was rebuilt has no lifetimes, so all of them are inferred.
        let own = inference.lifetimes(witness);
        let erased = if own.is_empty() {
            item
        } else {
            items.known(outer)
        };
        let mut lifetimes = inferred(erased.generics().lifetimes().len());
        lifetimes.extend_from_slice(own);
        Some(Outcome::Ready(inference.instantiate_at(
            item.table(),
            value,
            lifetimes.as_slice(),
            arguments.as_slice(),
            next,
        )))
    }

    /// The binding of the outer bound that could be at an `Apply`'s types, if there is just one.
    fn find_binding(
        &self,
        inference: &mut Inference,
        outer: Ty,
        witness: Ty,
        family: u32,
        next: &mut Vec<Goal>,
    ) -> Found
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table outer witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { HasFound inference.new.table result }
    {
        let Some(assumed) = self.assumed_by(inference, outer, next) else {
            return Found::Nothing;
        };

        binding_for(inference, assumed.bound(), family, witness)
    }

    /// The witness of a generic associated type's bounds, given that of the type. `clauses` gets a
    /// goal for each further witness that it takes.
    pub(crate) fn bounds_witness(
        &self,
        inference: &mut Inference,
        of_type: Ty,
        clauses: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table of_type }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table clauses.old clauses.new }
        ensures has { HasAny inference.new.table result }
    {
        if !matches!(inference.head(of_type), Head::Apply(_)) {
            return None;
        }
        let bound = self.assumed_by(inference, of_type, clauses)?.bound();
        let family = self
            .items()
            .bounds_family(trait_in(inference.head(bound))?)?;

        let mut all = SmallVec::from_slice(inference.children(bound));
        let mut own = SmallVec::from_slice(inference.children(of_type));
        for parameter in family.parameters().get(own.len().checked_sub(1)?..)? {
            if let Parameter::Witness(declared) = parameter {
                let bound = inference.instantiate_within(
                    family.item().table(),
                    *declared,
                    all.as_slice(),
                    clauses,
                );
                let witness = inference.fresh(UnknownKind::Any);
                clauses.push(Goal::Holds { bound, witness });
                all.push(witness);
                own.push(witness);
            }
        }
        let lifetimes = inferred(family.lifetime_count());
        Some(inference.make(
            Head::Apply(family.index()),
            lifetimes.as_slice(),
            own.as_slice(),
        ))
    }
}

/// Adds the goal that a witness's generic associated type is as a binding says.
pub(crate) fn require_binding(
    inference: &mut Inference,
    outer: Ty,
    family: u32,
    binding: Ty,
    next: &mut Vec<Goal>,
)
    requires { HasBoth inference.old.table outer binding }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures goals { AddsGoals inference.new.table next.old next.new }
{
    let lifetimes = inferred(inference.lifetimes(binding).len());
    let mut own = SmallVec::from_slice(&[outer]);
    if let [_, types @ ..] = inference.children(binding) {
        own.extend_from_slice(types);
    }

    next.push(Goal::Part {
        witness: inference.make(Head::Apply(family), lifetimes.as_slice(), own.as_slice()),
        index: types::FAMILY_TYPE,
        ty: inference.binding_at(binding, lifetimes.as_slice()),
    });
}

/// Of a binding and an `Apply`. In both, the types follow the first child.
fn types_fit(inference: &Inference, binding: Ty, witness: Ty) -> Fit
    requires { HasBoth inference.now.table binding witness }
{
    let mut worst = Fit::Yes;
    let given = inference.children(binding);
    for index in 1..given.len() {
        worst = worst.max(fit_together(inference, given[index], inference.child(witness, index)));
    }
    worst
}

fn binding_value(inference: &mut Inference, binding: Ty, witness: Ty) -> Option<Ty>
    requires { HasBoth inference.old.table binding witness }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { HasAny inference.new.table result }
{
    let given = SmallVec::from_slice(inference.children(binding));
    for index in 1..given.len() {
        let wanted = inference.child(witness, index);
        if !inference.unify(given.as_slice()[index], wanted) {
            return None;
        }
    }
    let lifetimes = SmallVec::from_slice(inference.lifetimes(witness));
    Some(inference.binding_at(binding, lifetimes.as_slice()))
}

fn binding_for(inference: &Inference, bound: Ty, family: u32, witness: Ty) -> Found
    requires { HasBoth inference.now.table bound witness }
    ensures { HasFound inference.now.table result }
{
    let mut found = Found::Nothing;
    for &binding in inference.children(bound) {
        if inference.head(binding) == Head::Binding(family) {
            match (types_fit(inference, binding, witness), found) {
                (Fit::Yes, _) => return Found::Witness(binding),
                (Fit::No, _) => {}
                (_, Found::Nothing) => found = Found::Witness(binding),
                _ => found = Found::Unsure,
            }
        }
    }
    found
}

pub(crate) fn inferred(count: usize) -> SmallVec<Lifetime> {
    let mut lifetimes = SmallVec::new();
    for _ in 0..count {
        lifetimes.push(Lifetime::Inferred);
    }
    lifetimes
}

/// Whether the arguments of each generic associated type in a header meet its `where` clauses. It
/// compares no lifetimes. `inference` is only scratch space.
pub fn check_families(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
) -> Result<(), Error>
    requires { IsIn items.now item.now }
{
    let table = item.table();
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        if matches!(table.head_at(ty), Head::Apply(_))
            && let Some(solver) = solver_for_header(items, impls, inference, item)
        {
            let outcome = check_clauses(&solver, inference, item, ty);
            unless_at_limit(inference, outcome)?;
        }
    }
    Ok(())
}

/// It assumes every bound that the header's author may. An alias isn't checked.
pub(crate) fn solver_for_header<'a>(
    items: &'a Items,
    impls: &'a Impls,
    inference: &mut Inference,
    item: &Item,
) -> Option<Solver<'a>>
    requires { IsIn items.now item.now }
    ensures { IfSome result (λ it. IsReady it inference.new × (it.items.now ≡ items.now)) }
{
    let with_all_bounds = match item.kind() {
        ItemKind::Alias(_) => return None,
        ItemKind::Type(it) if it.origin() != Origin::Written => return None,
        // The impls of an `impl Trait` have the only copy of the bounds that its author wrote.
        ItemKind::Impl(it) if !matches!(it.origin(), Origin::Written | Origin::Opaque(_)) => {
            return None;
        }
        ItemKind::Function(it) if matches!(it.implementation(), types::Implementation::Derived) => {
            return None;
        }
        ItemKind::Trait(_) => items.trait_with_bounds(item.id()),
        _ => impl_with_bounds(items, item).unwrap_or(item.id()),
    };
    let Some(assuming) = items.find_known(with_all_bounds) else {
        inference.note_flaw();
        return None;
    };
    inference.clear();
    Some(Solver::for_header(items, impls, inference, assuming))
}

/// The second hidden impl, given the first.
fn impl_with_bounds(items: &Items, item: &Item) -> Option<ItemId>
    requires { IsIn items.now item.now }
{
    let family = items.family_of_impl(item)?;
    Some(
        items
            .bounds_family(family.id())?
            .impl_in(family.outer_impl(item)?),
    )
}

/// A type can be named even at arguments that can't be dropped.
fn check_clauses(
    solver: &Solver<'_>,
    inference: &mut Inference,
    item: &Item,
    written: Ty,
) -> Result<(), Error>
    requires ready { IsReady solver.now inference.old }
    requires item { IsIn solver.now.items.now item.now }
    requires has { Has item.now.table written }
{
    let (parameters, mut goals) = (own_parameters(inference, item), inference.take_goals());
    let witness = inference.instantiate(item.table(), written, parameters.as_slice(), &mut goals);
    inference.part(witness, types::FAMILY_TYPE, &mut goals);
    if !solver.solve_fully(inference, goals) {
        return Err(Error::CyclicBound);
    }

    let (mut clauses, mut needed) = (Vec::new(), inference.take_goals());
    let assumed = with_header(solver, inference, witness, &mut clauses).unwrap_or(witness);
    solver.bounds_witness(inference, assumed, &mut clauses);
    for &goal in &clauses {
        if !matches!(goal, Goal::Holds { bound, .. } if trait_in(inference.head(bound)) == solver.items().lang(LangItem::Drop))
        {
            needed.push(goal);
        }
    }
    if solver.solve_fully(inference, needed) {
        Ok(())
    } else {
        Err(Error::UnmetClause)
    }
}

/// For an `Apply` of an impl: the same with the impl's header, which stands in for its own witness.
fn with_header(
    solver: &Solver<'_>,
    inference: &mut Inference,
    witness: Ty,
    goals: &mut Vec<Goal>,
) -> Option<Ty>
    requires ready { IsReady solver.now inference.old }
    requires has { Has inference.old.table witness }
    ensures keeps { Continues solver.now inference.old inference.new }
    ensures goals { AddsGoals inference.new.table goals.old goals.new }
    ensures has { HasAny inference.new.table result }
{
    let (Head::Apply(family), applied) = inference.node(witness) else {
        return None;
    };
    let (Head::Impl(id), children) = inference.node(applied[0]) else {
        return None;
    };
    let item = solver.items().known(id);
    let (_, declared) = implemented(item)?;
    let arguments = SmallVec::from_slice(children);
    let header = inference.instantiate(item.table(), declared, arguments.as_slice(), goals);

    let mut own = SmallVec::from_slice(&[header]);
    own.extend_from_slice(inference.children(witness).get(1..)?);
    let lifetimes = inferred(inference.lifetimes(witness).len());
    Some(inference.make(Head::Apply(family), lifetimes.as_slice(), own.as_slice()))
}

/// A check that stopped at a limit shows nothing, either way.
pub(crate) fn unless_at_limit(
    inference: &Inference,
    outcome: Result<(), Error>,
) -> Result<(), Error> {
    match inference.limit_reached() {
        Some(limit) => Err(Error::Reached(limit)),
        None => outcome,
    }
}
