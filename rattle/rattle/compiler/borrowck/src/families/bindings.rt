// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a bound says that a generic associated type is.

ghost { from Rattle.borrowck.specs.Ids.Rows use len };
ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasBinding, HasEvidence, HasValue, IsBinding, IsInstance, IsRegion, world
};
ghost { from Rattle.borrowck.specs.Internal.Known.Families use BindsFamily, types_in };
ghost { from Rattle.borrowck.specs.Internal.Known.Roles use AllFix };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Fits, IsWritten, Serves, Shows };
ghost { from Rattle.borrowck.specs.Internal.Terms.Families use IsBoundFamily };
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use only_growth };
ghost { from Rattle.known.specs.Scopes use Opens };
ghost { from Rattle.types.specs.Checks.Kinds use part_shows };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::context::{Scope, homes};
use crate::families::applying::Application;
use crate::families::{Binding, Clauses, type_count, type_regions};
use crate::ids::{EvidenceId, key};
use crate::range::IdRange;
use crate::regions::shapes::finding::Part;
use crate::regions::terms::{Frame, Next, OnEvidence, OnRegions, Task};
use crate::regions::{Argument, Instance, Region, Regions, Relations};
use crate::witnesses::Written;
use crate::witnesses::instances::{extend_arguments, trait_instance};
use crate::witnesses::lasting::are_callers;
use base::checked::to_u32;
use stack::Step;
use types::{FAMILY_TYPE, Family, Head, Table, Ty};
use walk::Preorder;

impl Relations {
    /// Whether a callee's types could be these of the body's.
    fn may_be_all(
        &self,
        scope: &Scope<'_>,
        callee: &Written<'_>,
        theirs: &[Ty],
        ours: &[Ty],
    ) -> bool
        requires serves { Serves scope.now self.now.tables }
        requires ids { IsInstance self.now.tables callee.now.within }
        requires opens { Opens scope.now callee.now.home }
        requires theirs {
            All
              (λ ty. Has callee.now.home.table.now ty × Fits callee.now.within callee.now.home ty)
              theirs.now
        }
        requires ours { All (Has scope.now.table.now) ours.now }
    {
        if theirs.len() != ours.len() {
            return false;
        }
        let mut pairs = Preorder::empty();
        pairs.enter_pairs(theirs, ours);
        while let Some((their, our)) = pairs.next() {
            let may_be = match scope.head(callee.home, their) {
                Head::Part(_) if !callee.within.is_own => true,
                Head::Parameter(index) if !callee.within.is_own => {
                    match self.tables.type_of(callee.within.arguments.at(index)) {
                        Some(ty) => may_be_same(scope.table, ty, our),
                        None => true,
                    }
                }
                head => {
                    let parts = homes::parts(callee.home, their, &callee.within);
                    enter_alike(&mut pairs, head, parts, scope.table, our)
                }
            };
            if !may_be {
                return false;
            }
        }
        true
    }
}

/// Requires a witness's generic associated type to be as a binding says.
pub fn meet_binding<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    shown: EvidenceId,
    index: u32,
    position: u32,
    typed: Option<Ty>,
) -> Next<'a>
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables shown }
    requires position { HasBinding relations.old.tables position }
    requires typed { IfSome typed (HasValue scope.now.table.now) }
    requires binds {
        BindsFamily relations.old.tables shown index (types_in scope.now.table.now typed)
    }
    ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
{
    relations.kept.is_in_doubt = true;
    let trait_id = relations.tables.evidence(shown).trait_id;
    let family = scope.items.family(trait_id, index).unwrap();
    let wanted = relations.tables.binding(position).regions;
    let (known, mut value) = (trait_instance(relations, scope, shown), wanted);
    let own = relations.cut(&mut value, to_u32(family.lifetime_count()));
    let instance = Instance::new(
        relations.concat(known.lifetimes, own),
        extend_arguments(relations, known.arguments, type_count(scope, typed)),
    );

    let mut slots = instance.arguments;
    slots.split_front(known.arguments.len());
    let bound = BoundFamily {
        shown,
        family,
        instance,
        typed,
        wanted,
        slots,
        next: 0,
        value,
    };
    bound.read_rest(relations, scope)
}

/// A family at the arguments that a binding has.
#[derive(Clone, Copy)]
pub struct BoundFamily<'a> {
    shown: EvidenceId,
    family: Family<'a>,
    instance: Instance,
    typed: Option<Ty>,
    wanted: Regions,
    /// The places of its type arguments.
    slots: IdRange<key::Argument>,
    next: u32,
    /// What is left of `wanted` for the value.
    value: Regions,
}

impl<'a> BoundFamily<'a> {
    fn read_rest(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsBoundFamily scope.now relations.old.tables self }
        ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
    {
        if let Some(written) = self.typed
            && self.next < self.slots.len()
        {
            let part = Part::new(
                relations,
                scope,
                written,
                self.wanted,
                self.next as usize + 1,
            );
            return Step::Call(
                Task::PartRegions(part),
                Frame::Regions(OnRegions::BindingArgument(self)),
            );
        }

        let no_types = Written {
            home: scope.home(),
            within: relations.tables.own(),
            lifetimes: &[],
            terms: &[],
        };
        let application = Application {
            whole: self.shown,
            family: self.family,
            instance: self.instance,
            binding: find_binding(relations, scope, self.shown, self.family.index(), &no_types),
            is_under_binder: false,
        };
        Step::Call(
            Task::Apply(application),
            Frame::Evidence(OnEvidence::BoundFamily(self.value)),
        )
    }

    pub fn after_argument(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        regions: Regions,
    ) -> Next<'a>
        requires state { IsBoundFamily scope.now relations.old.tables self }
        requires next { self.next < len self.slots }
        requires regions { regions.end ≤ relations.old.tables.regions }
        ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
    {
        relations.tables.set_type(self.slots.at(self.next), regions);
        let (value, next) = (
            without_last(relations, self.value, regions.len()),
            self.next + 1,
        );
        BoundFamily {
            value,
            next,
            ..self
        }
        .read_rest(relations, scope)
    }
}

pub fn after_bound_family<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    family: EvidenceId,
    value: Regions,
) -> Next<'a>
    requires serves { Serves scope.now relations.old.tables }
    requires family { HasEvidence relations.old.tables family }
    requires value { value.end ≤ relations.old.tables.regions }
    ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
{
    Step::Call(
        Task::Value(family, FAMILY_TYPE),
        Frame::Regions(OnRegions::Fixed(value)),
    )
}

pub fn find_fixed_witness(
    relations: &Relations,
    mut fixed: IdRange<key::Argument>,
    part: u32,
) -> Option<EvidenceId>
    requires { fixed.end ≤ relations.now.tables.arguments }
    ensures valid { IfSome result (HasEvidence relations.now.tables) }
    ensures shows {
        (trait : ℕ)
        → AllFix (world relations.now.tables) relations.now.tables.rows trait fixed.start fixed.end
        → IfSome result
            λ id. Shows relations.now.tables id (part_shows (world relations.now.tables) trait part)
    }
{
    loop {
        match relations.tables.argument(fixed.pop_front()?) {
            Argument::FixedWitness(index, evidence) if index == part => return Some(evidence),
            _ => {}
        }
    }
}

/// A promise under a `for<..>` gets none, since that could tie it to a lifetime outside its range.
pub fn binding_at(
    relations: &Relations,
    scope: &Scope<'_>,
    whole: EvidenceId,
    family: u32,
    own: &Written<'_>,
    lifetimes: Regions,
) -> Option<Binding>
    requires serves { Serves scope.now relations.now.tables }
    requires whole { HasEvidence relations.now.tables whole }
    requires own { IsInstance relations.now.tables own.now.within }
    requires reads { IsWritten scope.now own.now }
    requires lifetimes { lifetimes.end ≤ relations.now.tables.regions }
    ensures { IfSome result (IsBinding relations.now.tables) }
{
    if relations.is_reading_promises && !are_callers(&relations.tables, lifetimes) {
        return None;
    }
    find_binding(relations, scope, whole, family, own)
}

fn find_binding(
    relations: &Relations,
    scope: &Scope<'_>,
    whole: EvidenceId,
    family: u32,
    own: &Written<'_>,
) -> Option<Binding>
    requires serves { Serves scope.now relations.now.tables }
    requires whole { HasEvidence relations.now.tables whole }
    requires own { IsInstance relations.now.tables own.now.within }
    requires reads { IsWritten scope.now own.now }
    ensures { IfSome result (IsBinding relations.now.tables) }
{
    let mut fixed = relations.tables.evidence(whole).fixed;
    while let Some(argument) = fixed.pop_front() {
        match relations.tables.argument(argument) {
            Argument::FixedAt(index, position) if index == family && own.terms.is_empty() => {
                return Some(relations.tables.binding(position));
            }
            Argument::FixedAtTypes(index, position, written)
                if index == family
                    && (own.terms.is_empty() || is_binding_for(relations, scope, own, written)) => {
                return Some(relations.tables.binding(position));
            }
            _ => {}
        }
    }
    None
}

/// Type checking has shown that one of the `dyn`'s bindings fits, and that no other seems to. But it
/// doesn't read the `where` clauses of a generic associated type, so those get none.
fn is_binding_for(relations: &Relations, scope: &Scope<'_>, own: &Written<'_>, binding: Ty) -> bool
    requires serves { Serves scope.now relations.now.tables }
    requires own { IsInstance relations.now.tables own.now.within }
    requires reads { IsWritten scope.now own.now }
    requires binding { HasValue scope.now.table.now binding }
{
    let types = &scope.table.children_at(binding)[1..];
    relations.families.clauses != Clauses::Ignored
        && relations.may_be_all(scope, own, own.terms, types)
}

/// Whether two of the body's types could be the same.
fn may_be_same(table: &Table, theirs: Ty, ours: Ty) -> bool
    requires { Has table.now theirs × Has table.now ours }
{
    let mut pairs = Preorder::new((theirs, ours));
    while let Some((their, our)) = pairs.next() {
        let (head, parts) = (table.head_at(their), table.children_at(their));
        if !enter_alike(&mut pairs, head, parts, table, our) {
            return false;
        }
    }
    true
}

/// Whether a type with this head could be `ours`, apart from the pairs of parts, which it queues.
fn enter_alike<level l>(
    pairs: &mut Preorder<(Ty, Ty)>,
    head: Head,
    parts: &[Ty],
    table: &Table,
    ours: Ty,
) -> bool
where
    l >= 1,
    logic l
    requires { Has table.now ours }
    ensures {
        (Holds : _ → Type 0)
        → All Holds parts.now
        → All (λ it. Holds it.0 × Has table.now it.1) pairs.old
        → All (λ it. Holds it.0 × Has table.now it.1) pairs.new
    }
{
    if matches!(head, Head::Impl(_) | Head::BuiltIn(_)) {
        return true;
    }
    let children = table.children_at(ours);
    pairs.enter_pairs(parts, children);
    head.without_binder() == table.head_at(ours).without_binder() && parts.len() == children.len()
}

pub fn binding_value(relations: &mut Relations, binding: Binding, own: Instance) -> Regions
    requires binding { IsBinding relations.old.tables binding }
    requires own { IsInstance relations.old.tables own }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let (mut rest, types) = (binding.regions, type_regions(relations, own));
    let lifetimes = relations.cut(&mut rest, own.lifetimes.len());
    let len = rest.len().saturating_sub(types.len());
    let value = rest.split_front(len);
    if rest.len() == types.len() {
        relations.equate(rest, types);
    } else {
        relations.report(Error::NotGeneralEnough);
    }

    if binding.has_binder {
        refuse_bound(relations, own.lifetimes);
    }
    if binding.is_for_all {
        return substitute(relations, value, lifetimes, own.lifetimes);
    }
    relations.equate(lifetimes, own.lifetimes);
    value
}

fn substitute(relations: &mut Relations, regions: Regions, old: Regions, new: Regions) -> Regions
    requires regions { regions.end ≤ relations.old.tables.regions }
    requires old { old.end ≤ relations.old.tables.regions }
    requires new { new.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let (start, mut rest) = (relations.tables.next_region(), regions);
    while let Some(id) = rest.pop_front() {
        let region = replaced(relations, relations.tables.region(id), old, new);
        relations.tables.push_region(region);
    }
    relations.tables.regions_since(start)
}

fn replaced(relations: &Relations, region: Region, mut old: Regions, mut new: Regions) -> Region
    requires region { IsRegion relations.now.tables region }
    requires old { old.end ≤ relations.now.tables.regions }
    requires new { new.end ≤ relations.now.tables.regions }
    ensures { IsRegion relations.now.tables result }
{
    while let (Some(from), Some(to)) = (old.pop_front(), new.pop_front()) {
        if relations.tables.region(from) == region {
            return relations.tables.region(to);
        }
    }
    region
}

/// A flat list doesn't show its binders, so a bound lifetime can't be moved under another.
pub fn refuse_bound(relations: &mut Relations, mut moved: Regions)
    requires { moved.end ≤ relations.old.tables.regions }
    ensures { Grows relations.old.tables relations.new.tables }
{
    while let Some(id) = moved.pop_front() {
        if matches!(relations.tables.region(id), Region::Bound { .. }) {
            return relations.report(Error::NestedBinder);
        }
    }
}

/// A binding's regions end with those of its type arguments.
fn without_last(relations: &mut Relations, mut regions: Regions, count: u32) -> Regions
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures within { result.end ≤ regions.end }
    ensures fits { (count ≤ regions.end - regions.start) ⊎ (relations.new.tables.refused ≡ 1) }
{
    let len = regions.len();
    if count > len {
        relations.tables.refuse();
        return IdRange::empty();
    }
    regions.split_front(len - count)
}
