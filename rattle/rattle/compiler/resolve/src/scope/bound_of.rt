// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bound that a witness shows. It may follow from another's bound, so finding it is a [`Machine`].

ghost { from Rattle.resolve.specs.Scopes use IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use Adds, HasTrait, IsBound, IsFact, KnowsTypesOf };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use super::projection::{binds_of, opened_at};
use super::search::OpenGoals;
use super::witness::{fixed_parts, fixed_witness};
use crate::scope::{Fact, Scope, Searching};
use crate::terms::{Arguments, TraitBound, are_same};
use base::{ItemId, SmallVec};
use stack::Step;
use types::proved::Inference;
use types::{Head, Item, Lifetime, Ty};

/// What waits for the bound of another witness.
#[derive(Clone, Copy)]
pub(crate) enum Frame {
    /// This part, which is at this index, waits for the bound of the whole.
    Whole(Ty, u32),
    /// A part waits for the bound of its fixed witness. Failing that, it has this declared bound.
    Fixed(TraitBound),
    /// An `Apply` of the family at this index waits for the bound of its outer witness.
    Outer(Ty, u32),
}

pub(crate) type Next = Step<Ty, Frame, Option<TraitBound>>;

impl<'a> Scope<'a> {
    ghost { from Rattle.resolve.specs.Steps.BoundOf use IsFrame, IsNext };

    pub(super) fn bound_of(&self, types: &mut Inference, witness: Ty) -> Option<TraitBound>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        let first_type = types.spent();
        stack::run(
            &mut Searching {
                scope: self,
                types,
                first_type,
                open: OpenGoals::new(),
            },
            witness,
        )
    }

    pub(crate) fn start_bound_of(&self, types: &mut Inference, witness: Ty) -> Next
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsNext (items_of self.now) types.new.table result }
    {
        if let Some(bound) = self.assumed_bound(types, witness) {
            return Step::Done(Some(bound));
        }

        match types.head(witness) {
            Head::Impl(id) => Step::Done(self.bound_of_impl(types, id, witness)),
            Head::BuiltIn(id) => Step::Done(self.bound_of_call(types, id, witness)),
            Head::Part(index) => Step::Call(types.child(witness, 0), Frame::Whole(witness, index)),
            Head::Apply(index) => Step::Call(types.child(witness, 0), Frame::Outer(witness, index)),
            _ => Step::Done(None),
        }
    }

    pub(super) fn assumed_bound(&self, types: &Inference, witness: Ty) -> Option<TraitBound>
        requires ready { IsReady self.now types.now }
        requires has { Has types.now.table witness }
        ensures { IfSome result (IsBound (items_of self.now) types.now.table) }
    {
        for fact in self.facts.as_slice() {
            if are_same(types, fact.witness, witness) {
                return Some(fact.shown());
            }
        }
        None
    }

    pub(crate) fn resume_bound_of(
        &self,
        types: &mut Inference,
        frame: Frame,
        found: Option<TraitBound>,
    ) -> Next
        requires frame { IsFrame (items_of self.now) types.old.table frame }
        requires found { IfSome found (IsBound (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsNext (items_of self.now) types.new.table result }
    {
        match frame {
            Frame::Whole(part, index) => Step::or_none(self.bound_of_part(
                types, part, found, index,
            )),
            Frame::Fixed(declared) => Step::Done(Some(found.unwrap_or(declared))),
            Frame::Outer(witness, index) => Step::Done(self.bound_of_apply(
                types, witness, found, index,
            )),
        }
    }

    fn bound_of_impl(&self, types: &mut Inference, id: ItemId, witness: Ty) -> Option<TraitBound>
        requires { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        // An impl isn't defined while its own header resolves.
        let item = self.items().find_known(id)?;
        let declared = self.items().header_bound(item)?;
        Some(Arguments::of(types, witness).apply_bound(types, item.table(), declared))
    }

    /// The same as `bound_of`, but an impl's associated types may be left out.
    pub(super) fn trait_shown(&self, types: &mut Inference, witness: Ty) -> Option<TraitBound>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        if let Head::Impl(id) = types.head(witness)
            && self.assumed_bound(types, witness).is_none()
        {
            let item = self.items().find_known(id)?;
            let declared = self.items().header_bound(item)?;
            return Some(self.bound_on_trait(types, &Arguments::of(types, witness), item, declared));
        }
        self.bound_of(types, witness)
    }

    /// An impl's bound with no need for its associated types. They may hold witnesses, so copying
    /// them at each step of a search is slow.
    pub(super) fn bound_on_trait(
        &self,
        types: &mut Inference,
        arguments: &Arguments,
        item: &Item,
        declared: (ItemId, Ty),
    ) -> TraitBound
        requires arguments { HasAll types.old.table arguments.now.terms }
        requires item { KnowsTypesOf (items_of self.now) item.now }
        requires declared {
            HasTrait (items_of self.now) declared.0 × Has item.now.table declared.1
        }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsBound (items_of self.now) types.new.table result }
    {
        let table = item.table();
        if binds_of(table.head_at(declared.1)) > 0 {
            return arguments.apply_bound(types, table, declared);
        }
        let of_trait = arguments.apply_to_trait(types, table, declared.1);
        of_trait.make_bound(self.items(), types, declared.0, true)
    }

    fn bound_of_part(
        &self,
        types: &mut Inference,
        part: Ty,
        of_whole: Option<TraitBound>,
        index: u32,
    ) -> Option<Next>
        requires has { Has types.old.table part }
        requires of_whole { IfSome of_whole (IsBound (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let lifetimes = SmallVec::from_slice(types.lifetimes(part));
        let taken = lifetimes.as_slice();
        let fact = Fact::new(
            opened_at(self.items(), types, of_whole?, taken),
            types.child(part, 0),
        );
        let declared = self.declared_part(types, fact, taken, index)?;
        if let Some(witness) = fixed_witness(types, fact.bound, index) {
            return Some(Step::Call(witness, Frame::Fixed(declared)));
        }
        let found = self.open_part(types, fact, taken, index, declared);
        Some(Step::Done(Some(found.shown())))
    }

    /// What a part of a witness shows, if that part is a witness too.
    pub(super) fn part_fact(&self, types: &mut Inference, fact: Fact, index: u32) -> Option<Fact>
        requires ready { IsReady self.now types.old }
        requires fact { IsFact (items_of self.now) types.old.table fact }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsFact (items_of self.now) types.new.table) }
    {
        self.part_fact_at(types, fact, &[], index)
    }

    /// The same, where the fact's bound is at these lifetimes of its witness's `for<..>`.
    pub(super) fn part_fact_at(
        &self,
        types: &mut Inference,
        fact: Fact,
        taken: &[Lifetime],
        index: u32,
    ) -> Option<Fact>
        requires ready { IsReady self.now types.old }
        requires fact { IsFact (items_of self.now) types.old.table fact }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsFact (items_of self.now) types.new.table) }
    {
        let declared = self.declared_part(types, fact, taken, index)?;
        match fixed_witness(types, fact.bound, index) {
            Some(witness) => Some(Fact::new(
                self.bound_of(types, witness).unwrap_or(declared),
                witness,
            )),
            None => Some(self.open_part(types, fact, taken, index, declared)),
        }
    }

    /// The bound that the trait declares for a part, at the fact's arguments.
    fn declared_part(
        &self,
        types: &mut Inference,
        fact: Fact,
        taken: &[Lifetime],
        index: u32,
    ) -> Option<TraitBound>
        requires { IsFact (items_of self.now) types.old.table fact }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        let item = self.items().present(fact.trait_id);
        let (trait_id, declared) = self.items().part_bound(item, index as usize)?;
        let arguments = Arguments::of_trait(types, fact.bound, fact.witness);
        let ty = arguments.apply_at(types, item.table(), declared, taken);
        Some(TraitBound { trait_id, ty })
    }

    /// A part whose witness the fact doesn't fix, with what the fact fixes inside the part.
    fn open_part(
        &self,
        types: &mut Inference,
        fact: Fact,
        taken: &[Lifetime],
        index: u32,
        declared: TraitBound,
    ) -> Fact
        requires fact { IsFact (items_of self.now) types.old.table fact }
        requires declared { IsBound (items_of self.now) types.old.table declared }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsFact (items_of self.now) types.new.table result }
    {
        let (head, mut full) = Arguments::with_head(types, declared.ty);
        full.extend(fixed_parts(types, fact.bound, index).as_slice());

        let bound = declared.like(full.make(types, head));
        Fact::new(bound, types.make(Head::Part(index), taken, &[fact.witness]))
    }

    /// `witness` is an `Apply` of the family at `index` in the outer bound's trait.
    pub(super) fn bound_of_apply(
        &self,
        types: &mut Inference,
        witness: Ty,
        outer: Option<TraitBound>,
        index: u32,
    ) -> Option<TraitBound>
        requires has { Has types.old.table witness }
        requires outer { IfSome outer (IsBound (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        let outer = outer?;
        let family = self.items().family(outer.trait_id, index)?;
        let mut arguments = Arguments::of_trait(types, outer.ty, types.child(witness, 0));
        arguments.add_own(&Arguments::of(types, witness));
        Some(arguments.make_bound(self.items(), types, family.id(), true))
    }
}
