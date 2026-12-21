// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A witness's parts: `Self`, its associated types, and the witnesses of their bounds.

mod library_drops;

ghost { from Rattle.traits.specs.Pending use CanNest, IfNeeds, IsPart };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Arity use HasAllChildren };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes, IsClosed, parameters_at };
ghost {
  from Rattle.types.specs.Known use
    AddsNode, AddsNothing, AreEnough, IsImpl, IsImplIn, IsIn, IsItem, IsTrait
};
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IfSome };

use crate::bounds::{
    are_equal, arguments_of, first_part, fixed_values, impl_witness, open, own_parameters, trait_in,
};
use crate::check::constrained::check_constrained;
use crate::impls::implemented;
use crate::named::supertrait_by_name;
use crate::proved::{Solver, is_from_dyn};
use crate::solver::pending::{Outcome, PartOfImpl, SolvingPart, Unchosen, Wanted};
use crate::{Error, Impls, Pretense, Progress};
use base::{ItemId, SmallVec, checked};
use limits::Limit;
use types::proved::Inference;
use types::{Edits, Goal, Head, Item, ItemKind, Items, LangItem, Part, Table, Ty, UnknownKind};
use walk::{Postorder, Seen, Step};

/// Stores in an impl the witnesses of its supertraits and of its associated types' bounds, for the
/// passes that run no solver. It is false if one is missing or a parameter is undecided, which
/// [`check_item`](crate::check_item) reports, or if the solver gave up. Those passes then may not
/// run. `inference` is only scratch space.
pub fn add_witnesses(
    items: &mut Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> bool
    requires { IsItem items.old id }
{
    let Ok(completed) = complete(items, impls, inference, id) else {
        return false;
    };
    if let Some(item) = completed {
        items.insert(item);
    }
    true
}

/// Like [`add_witnesses`], but it leaves the change for later, so that many threads can share the items.
pub fn find_witnesses(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
    edits: &mut Edits<Item>,
) -> bool
    requires { IsItem items.now id }
{
    let Ok(completed) = complete(items, impls, inference, id) else {
        return false;
    };
    if let Some(item) = completed {
        edits.push(items, items.known(id), item);
    }
    true
}

/// The item with its witnesses, if it needs any.
fn complete(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> Result<Option<Item>, Error>
    requires { IsItem items.now id }
{
    let item = items.known(id);
    let (ItemKind::Impl(written), Some((trait_id, _))) = (item.kind(), implemented(item)) else {
        return Ok(None);
    };
    // A body that used the impl would be left with an unknown argument.
    check_constrained(impls, item)?;

    let parts = items.known_trait(trait_id).parts();
    if !parts.iter().any(|it| matches!(it, Part::Witness(_))) {
        return Ok(None);
    }

    inference.clear();
    let solver = Solver::new(items, impls, inference, id);
    let mut witnesses = SmallVec::new();
    for position in 0..parts.len() {
        if let Part::Witness(_) = &parts[position] {
            let index = checked::to_u32(position);
            let witness = solver
                .impl_part(inference, item, index)
                .ok_or(Error::UnmetBound(index))?;
            if !solver.has_only_finite_types(inference, witness) {
                return Err(Error::EndlessType);
            }
            let named = solver.with_drops_by_parts(inference, witness);
            witnesses.push((index, named));
        }
    }
    if let Some(limit) = inference.limit_reached() {
        return Err(Error::Reached(limit));
    }
    Ok(Some(item.with_witnesses(written, inference, witnesses.as_slice())))
}

impl<'a> Solver<'a> {
    /// Whether an impl's associated types can be worked out at these arguments. The borrow checker
    /// works out all of them, even those that nothing names.
    pub fn has_finite_types(&self, inference: &mut Inference, witness: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
    {
        let Head::Impl(id) = inference.head(witness) else {
            return true;
        };
        for &index in parts_with_projections(self.items(), id).as_slice() {
            let ty = inference.fresh(UnknownKind::Any);
            if self.solve(
                inference,
                Goal::Part { witness, index, ty },
                &mut Vec::new(),
            ) == Progress::GaveUp
            {
                return false;
            }
        }
        true
    }

    /// The same, for each impl in a witness.
    pub(crate) fn has_only_finite_types(&self, inference: &mut Inference, witness: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
    {
        // Some passes still read an impl's witnesses as trees.
        if inference.is_too_large_to_infer(witness, self.items().limits()) {
            return false;
        }
        let (mut walk, mut seen) = (Postorder::new(witness), Seen::new());
        loop {
            match walk.step() {
                Step::Enter(part) if !seen.is_new(inference.resolve(part)) => walk.finish(()),
                Step::Enter(part) => walk.open(part, inference.children(part)),
                Step::Leave(part) => {
                    if !self.has_finite_types(inference, part) {
                        return false;
                    }
                    walk.finish(());
                }
                Step::Done => return true,
            }
        }
    }

    pub(crate) fn impl_part(&self, inference: &mut Inference, item: &Item, index: u32) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires item { IsImplIn self.now.items.now item.now }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let mut goals = inference.take_goals();
        let ty = require_own_part(inference, item, index, &mut goals);
        let is_solved = self.solve_fully(inference, goals);
        if_decided(inference, is_solved, ty)
    }

    pub(crate) fn solve_part(
        &self,
        inference: &mut Inference,
        witness: Ty,
        index: u32,
        ty: Ty,
        next: &mut Vec<Goal>,
    ) -> SolvingPart<'a>
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table witness ty }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IfNeeds result (CanNest self.now.items.now inference.new.table) }
    {
        let wanted = Wanted::new(ty, self.pretense() == Pretense::AnyWitness);
        let (head, children) = inference.node(witness);
        let part = match head {
            Head::Unknown(_) => return Outcome::Ready(Progress::Stuck),
            Head::Error => Some(witness),
            Head::Impl(id) => {
                let (item, arguments) = (self.items().known(id), SmallVec::from_slice(children));
                let part = self.part_of_impl(inference, item, witness, arguments, index, next);
                return wanted.settle_or_wait(inference, part);
            }
            Head::BuiltIn(trait_id) => {
                let self_ty = children[0];
                self.part_of_built_in(inference, trait_id, witness, self_ty, index, next)
            }
            Head::Apply(family) => {
                let outer = children[0];
                return self.solve_family_part(inference, witness, outer, family, index, ty, next);
            }
            _ => self.part_of_assumed(inference, witness, index, next),
        };
        Outcome::Ready(wanted.settle(inference, part))
    }

    /// An impl's witnesses are chosen where it is written. A search from anywhere else might find others,
    /// with other associated types.
    pub(crate) fn part_of_impl(
        &self,
        inference: &mut Inference,
        item: &Item,
        witness: Ty,
        arguments: SmallVec<Ty>,
        index: u32,
        next: &mut Vec<Goal>,
    ) -> Option<PartOfImpl<'a>>
        requires ready { IsReady self.now inference.old }
        requires item { IsImplIn self.now.items.now item.now }
        requires has { Has inference.old.table witness }
        requires arguments { HasAll inference.old.table arguments × AreEnough item.now arguments }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IfSome result (IsPart self.now.items.now inference.new.table) }
    {
        if let Some(of_part) = trait_of_part(self.items(), item, index)
            && !goes_by_type(of_part)
            && !self.is_own_witness(inference, witness)
        {
            return self.chosen_part(inference, item.id(), arguments, index, next);
        }
        let part = self.part_by_header(
            inference,
            item,
            witness,
            arguments.as_slice(),
            index,
            item.is_named_impl(),
            next,
        );
        Some(Outcome::Ready(part?))
    }

    /// A type is as the header says, and a witness gets a search.
    pub(crate) fn part_by_header(
        &self,
        inference: &mut Inference,
        item: &Item,
        witness: Ty,
        arguments: &[Ty],
        index: u32,
        prefers_namesakes: bool,
        next: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        requires arguments {
            HasAll inference.old.table arguments.now × AreEnough item.now arguments.now
        }
        requires item { IsIn self.now.items.now item.now }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { HasAny inference.new.table result }
    {
        let (trait_id, header) = implemented(item)?;
        let table = item.table();

        if let Part::Type(_) = self
            .items()
            .known_trait(trait_id)
            .parts()
            .get(index as usize)?
        {
            let written = if index == 0 {
                first_part(table, header)
            } else {
                written_part(item, header, index)?
            };
            return Some(inference.instantiate(table, written, arguments, next));
        }

        let mut trait_arguments = SmallVec::new();
        for &written in table.children_at(header) {
            if !matches!(table.head_at(written), Head::Binding(_)) {
                trait_arguments.push(inference.instantiate(table, written, arguments, next));
            }
        }
        trait_arguments.push(witness);

        let bound = self.part_bound(inference, trait_id, trait_arguments.as_slice(), index, next)?;
        let part = require(inference, bound, next);
        if prefers_namesakes
            && let Some(namesake) = supertrait_by_name(self.items(), inference, item, index, bound)
        {
            inference.unify(part, namesake);
        }
        Some(part)
    }

    /// Whether it is this solver's impl, at its own parameters.
    fn is_own_witness(&self, inference: &mut Inference, witness: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures { Continues self.now inference.old inference.new }
    {
        let item = match inference.head(witness) {
            Head::Impl(id) if id == self.item().id() => self.items().known(id),
            _ => return false,
        };
        let parameters = own_parameters(inference, item);
        let own = impl_witness(inference, item, parameters.as_slice());
        are_equal(inference, own, witness)
    }

    /// Until the impl has its witnesses, a solver of its own has to find this one.
    #[inline(never)]
    fn chosen_part(
        &self,
        inference: &mut Inference,
        id: ItemId,
        arguments: SmallVec<Ty>,
        index: u32,
        next: &mut Vec<Goal>,
    ) -> Option<PartOfImpl<'a>>
        requires ready { IsReady self.now inference.old }
        requires arguments { HasAll inference.old.table arguments }
        requires is_impl { IsImpl self.now.items.now id }
        requires count { parameters_at self.now.items.now id ≤ length arguments }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IfSome result (IsPart self.now.items.now inference.new.table) }
    {
        let item = self.items().find_known(id)?;
        if let Some(stored) = stored_part(item, index) {
            let witness = inference.instantiate(item.table(), stored, arguments.as_slice(), next);
            let part = self.without_library_drops(inference, witness, arguments.as_slice(), next);
            // Measuring it lets the next step see that it is smaller.
            inference.settled(part);
            return Some(Outcome::Ready(part));
        }
        let nesting = self.nesting().saturating_add(1);
        if nesting > self.items().limits().max_nested_solvers {
            inference.give_up_at(Limit::NestedSolvers);
            return None;
        }
        Some(Outcome::Needs(Box::new(Unchosen {
            item,
            index,
            arguments,
            nesting,
        })))
    }

    /// The only associated type of a built-in trait is the output of a call or a future.
    fn part_of_built_in(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        witness: Ty,
        self_ty: Ty,
        index: u32,
        next: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table witness self_ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { HasAny inference.new.table result }
    {
        match self
            .items()
            .known_trait(trait_id)
            .parts()
            .get(index as usize)?
        {
            Part::Type(_) if index == 0 => Some(self_ty),
            Part::Type(_) if let &[_, _, output] = inference.children(witness) => Some(output),
            Part::Type(_) => match signature_of(inference, self_ty) {
                Some(signature) => Some(inference.child(signature, 0)),
                None => inference.children(self_ty).first().copied(),
            },
            Part::Family(_) => None,
            Part::Witness(_) => {
                let count = self
                    .items()
                    .known(trait_id)
                    .generics()
                    .parameters()
                    .len()
                    .saturating_sub(1);
                let mut trait_arguments = SmallVec::from_slice(
                    inference.children(witness).get(..count)?,
                );
                trait_arguments.push(witness);
                let bound = self.part_bound(
                    inference,
                    trait_id,
                    trait_arguments.as_slice(),
                    index,
                    next,
                )?;
                Some(require(inference, bound, next))
            }
        }
    }

    /// Unless the bound fixes it, the part stays a projection, which is equal only to itself.
    pub(crate) fn part_of_assumed(
        &self,
        inference: &mut Inference,
        witness: Ty,
        index: u32,
        next: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { HasAny inference.new.table result }
    {
        let assumed = self.assumed_by(inference, witness, next)?;
        let bound = assumed.bound();
        if index == 0
            && let Some(&self_ty) = arguments_of(inference, bound).first()
        {
            return Some(self_ty);
        }

        for &value in fixed_values(inference, bound, index).as_slice() {
            if !matches!(inference.head(value), Head::Binding(_)) {
                return Some(value);
            }
        }

        // No type names a `dyn`'s hidden witness, so there is nothing to take a projection from.
        let parts = self
            .items()
            .known_trait(trait_in(inference.head(bound))?)
            .parts();
        if !matches!(parts.get(index as usize)?, Part::Type(_)) {
            Some(inference.make(Head::Part(index), &[], &[witness]))
        } else if is_from_dyn(inference, witness) {
            None
        } else {
            Some(assumed.projection(inference, witness, index))
        }
    }

    /// What a trait's part is a witness of, at these arguments.
    fn part_bound(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        arguments: &[Ty],
        index: u32,
        next: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires arguments { HasAll inference.old.table arguments.now }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { HasAny inference.new.table result }
    {
        let Part::Witness(declared) = self
            .items()
            .known_trait(trait_id)
            .parts()
            .get(index as usize)?
        else {
            return None;
        };
        Some(inference.instantiate_counting(
            self.items().known(trait_id),
            *declared,
            arguments,
            next,
        ))
    }
}

fn require(inference: &mut Inference, bound: Ty, next: &mut Vec<Goal>) -> Ty
    requires { Has inference.old.table bound }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures goals { AddsGoals inference.new.table next.old next.new }
    ensures has { Has inference.new.table result }
{
    let witness = inference.fresh(UnknownKind::Any);
    next.push(Goal::Holds { bound, witness });
    witness
}

/// `Drop` and the markers leave nothing to choose.
fn goes_by_type(of_part: &Item) -> bool {
    matches!(of_part.kind(), ItemKind::Trait(it) if it.is_marker())
        || of_part.lang() == Some(LangItem::Drop)
}

/// If this part of an impl is a witness, its trait.
pub(crate) fn trait_of_part<'a>(items: &'a Items, of_impl: &Item, index: u32) -> Option<&'a Item>
    requires { IsIn items.now of_impl.now }
{
    let item = items.find_known(implemented(of_impl)?.0)?;
    let ItemKind::Trait(it) = item.kind() else {
        return None;
    };
    match it.parts().get(index as usize)? {
        Part::Witness(bound) => items.find_known(trait_in(item.table().head_at(*bound))?),
        _ => None,
    }
}

fn stored_part(item: &Item, index: u32) -> Option<Ty>
    requires { HasItsTypes item.now }
    ensures { HasAny item.now.table result }
{
    let ItemKind::Impl(it) = item.kind() else {
        return None;
    };
    for &(part, witness) in it.witnesses() {
        if part == index {
            return Some(witness);
        }
    }
    None
}

/// The associated type that an impl's header fixes.
fn written_part(item: &Item, header: Ty, index: u32) -> Option<Ty>
    requires has { Has item.now.table header }
    requires children { HasAllChildren item.now.table }
    ensures { HasAny item.now.table result }
{
    let table = item.table();
    for &part in table.children_at(header) {
        if table.head_at(part) == Head::Binding(index) {
            return Some(first_part(table, part));
        }
    }
    None
}

/// The signature by which a closure or a safe function pointer is called.
pub(crate) fn signature_of(inference: &mut Inference, ty: Ty) -> Option<Ty>
    requires { Has inference.old.table ty }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { HasAny inference.new.table result }
{
    let signature = match inference.head(ty) {
        Head::Closure(_) => inference.child(ty, 0),
        Head::Function {
            is_unsafe: false,
            ..
        } => ty,
        _ => return None,
    };
    Some(open(inference, signature))
}

/// The associated types that an impl defines by other associated types.
fn parts_with_projections(items: &Items, id: ItemId) -> SmallVec<u32>
    requires { IsClosed items.now }
{
    let mut parts = SmallVec::new();
    if let Some(item) = items.find_known(id)
        && let ItemKind::Impl(it) = item.kind()
        && let Some(header) = it.implements()
    {
        for &part in item.table().children_at(header) {
            if let Head::Binding(index) = item.table().head_at(part)
                && has_projection(item.table(), part)
            {
                parts.push(index);
            }
        }
    }
    parts
}

fn has_projection(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    table.any_part(ty, |part| matches!(table.head_at(part), Head::Part(_)))
}

/// An unknown, with the goal that it is a part of the impl at its own parameters.
pub(crate) fn require_own_part(
    inference: &mut Inference,
    item: &Item,
    index: u32,
    goals: &mut Vec<Goal>,
) -> Ty
    ensures keeps {
        AddsNode inference.old.table inference.new.table
          (Head.Impl item.now.path.id)
          (length item.now.generics.parameters)
    }
    ensures goals { AddsGoals inference.new.table goals.old goals.new }
    ensures has { Has inference.new.table result }
{
    let parameters = own_parameters(inference, item);
    let witness = impl_witness(inference, item, parameters.as_slice());
    let ty = inference.fresh(UnknownKind::Any);
    goals.push(Goal::Part { witness, index, ty });
    ty
}

pub(crate) fn if_decided(inference: &Inference, is_solved: bool, ty: Ty) -> Option<Ty>
    requires { Has inference.now.table ty }
    ensures { HasAny inference.now.table result }
{
    if is_solved && !inference.has_unknown(ty) {
        Some(inference.resolve(ty))
    } else {
        None
    }
}
