// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the witness of a generic associated type shows. See [`types::Family`].

pub mod applying;
pub mod bindings;
pub mod clauses;
pub mod members;
pub mod nested;
pub mod openings;
pub mod projections;

ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasEvidence, HasOrigin, HasRoom, HasValue, IsArgument, IsInstance, IsSource, role_in,
    world
};
ghost {
  from Rattle.borrowck.specs.Internal.Known.Families use EndsWith, IsApplied, Joins, types_in
};
ghost { from Rattle.borrowck.specs.Internal.Known.Roles use AllFix };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    Applies, IsWritten, Sees, Serves, Shows, SuppliesAll, applied, shown_in
};
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use Implements };
ghost { from Rattle.known.specs.Families use IsFamilyOf, IsInside };
ghost { from Rattle.known.specs.Roles use fixed_at };
ghost { from Rattle.known.specs.Scopes use reach, seen };
ghost { from Rattle.known.specs.Witnesses use BindsWitness, EndsInWitness, IsBindingOf, SuitFrom };
ghost { from Rattle.known.specs.World use IsImpl, KnowsHead, lifetimes_of, parameters_of };
ghost { from Rattle.types.specs.Checks.Kinds use bound_trait, impl_shows, parameter_count };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from RattleLemmas.Options use IfSome, OnNone, and_then as option_and_then };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::Error;
use crate::context::{Home, Scope};
use crate::families::applying::Naming;
use crate::families::projections::opaque_family;
use crate::ids::{ArgumentId, EvidenceId, OriginId, key};
use crate::range::IdRange;
use crate::regions::terms::Task;
use crate::regions::{Argument, Instance, Regions, Relations};
use crate::witnesses::instances::extend_arguments;
use crate::witnesses::{Source, Written};
use base::ItemId;
use limits::EffortConfig;
use types::{FAMILY_TYPE, Family, Head, Lifetime, Table, Ty};
use walk::Preorder;

/// What naming a generic associated type does with the lifetimes in its `where` clauses.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Clauses {
    Required,
    /// In the function's own signature, since each caller shows them.
    Assumed,
    /// In a bound that is being shown. Its `for<..>` ranges only over the lifetimes at which they hold,
    /// since using the bound requires them.
    Limiting,
    /// Where they have been checked already, as in an impl's value.
    Ignored,
}

/// Such as `Item<'a> = &'a u8`, in a bound or a `dyn`.
#[derive(Clone, Copy)]
pub struct Binding {
    /// Its lifetimes, its value's, and then its type arguments'.
    regions: Regions,
    is_for_all: bool,
    /// Whether its value has one of those lifetimes under a binder of its own.
    has_binder: bool,
}

#[derive(Clone, Copy)]
pub struct Families {
    /// How many impls' values are being read, one inside another, and how many more may be before the first is done.
    depth: u32,
    fuel: u32,
    /// Whether any of those is named under a `for<..>` that hasn't been opened.
    is_under_binder: bool,

    pub clauses: Clauses,
}

impl Families {
    pub fn new() -> Self {
        Families {
            clauses: Clauses::Required,
            depth: 0,
            fuel: 0,
            is_under_binder: false,
        }
    }

    pub fn clear(&mut self) {
        self.clauses = Clauses::Required;
    }

    /// Returns the mode to go back to.
    #[inline]
    pub fn enter(&mut self, clauses: Clauses) -> Clauses {
        let outer = self.clauses;
        if outer != Clauses::Ignored {
            self.clauses = clauses;
        }
        outer
    }
}

impl Relations {
    #[inline]
    pub fn note_type(&mut self, argument: ArgumentId, ty: Ty)
        requires { Has self.old.tables.table ty }
        ensures { Grows self.old.tables self.new.tables }
    {
        if self.tables.has_bindings() {
            self.tables.note_type(argument, ty);
        }
    }

    /// `written` has the lifetimes and children of an `Apply`.
    pub fn family_evidence(
        &mut self,
        scope: &Scope<'_>,
        index: u32,
        written: &Written<'_>,
    ) -> EvidenceId
        requires serves { Serves scope.now self.old.tables }
        requires ids { IsInstance self.old.tables written.now.within }
        requires reads { IsWritten scope.now written.now }
        requires supplies { SuppliesAll self.old.tables written.now }
        requires applies { Applies self.old.tables written.now index }
        requires outer { 0 < length written.now.terms.now }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { HasEvidence self.new.tables result }
        ensures shows { Shows self.new.tables result (applied self.old.tables written.now index) }
    {
        let naming = Naming {
            index,
            written: *written,
        };
        self.run(scope, Task::FamilyEvidence(naming)).evidence()
    }

    /// An interface may pass on an impl without its hidden ones.
    fn hidden_impl(
        &mut self,
        scope: &Scope<'_>,
        family: Family<'_>,
        outer: ItemId,
    ) -> Option<ItemId>
        requires family { IsFamilyOf (reach scope.now) family }
        requires outer {
            IsImpl (reach scope.now) outer
            × (impl_shows (seen scope.now) outer ≡ Some family.outer.now.path.id)
        }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures found { IfSome result (IsInside (reach scope.now) family outer) }
        ensures refused { OnNone result (self.new.tables.refused ≡ 1) }
    {
        let found = scope.items.hidden_impl(family, outer);
        if found.is_none() {
            self.tables.refuse();
        }
        found
    }
}

pub fn add_binding(
    relations: &mut Relations,
    table: &Table,
    index: u32,
    written: Ty,
    regions: Regions,
) -> Argument
    requires ids { regions.end ≤ relations.old.tables.regions }
    requires has { Has table.now written }
    requires own {
        1 < length (node_at table.now written).children → table.now ≡ relations.old.tables.table
    }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsArgument relations.new.tables result }
    ensures role {
        role_in relations.new.tables result
        ≡ fixed_at index (length (node_at table.now written).children - 1)
    }
{
    relations.kept.is_in_doubt = true;
    let is_for_all = matches!(
        table.lifetimes_at(written).first(),
        Some(Lifetime::HigherRanked { depth: 0, .. })
    );
    let position = relations.tables.push_binding(Binding {
        regions,
        is_for_all,
        has_binder: has_lifetime_under_binder(table, written),
    });
    if table.children_at(written).len() > 1 {
        Argument::FixedAtTypes(index, position, written)
    } else {
        Argument::FixedAt(index, position)
    }
}

/// `whole` is what the first term shows.
fn applied_family<'a>(
    relations: &Relations,
    scope: &Scope<'a>,
    whole: EvidenceId,
    index: u32,
    written: &Written<'_>,
) -> Family<'a>
    requires sees { Sees scope.now relations.now.tables }
    requires whole { HasEvidence relations.now.tables whole }
    requires shows {
        Shows relations.now.tables whole (
          option_and_then
            (shown_in relations.now.tables written.now.home)
            (slice_get written.now.terms.now 0))
    }
    requires applies { Applies relations.now.tables written.now index }
    ensures family { IsFamilyOf (reach scope.now) result }
    ensures outer { Shows relations.now.tables whole (Some result.outer.now.path.id) }
    ensures id { applied relations.now.tables written.now index ≡ Some result.item.now.path.id }
    ensures count {
        parameter_count result.outer.now + length written.now.terms.now
        ≡ parameter_count result.item.now
    }
    ensures suit {
        SuitFrom
          (world relations.now.tables)
          written.now.home.table.now written.now.home.generics.now result.item.now
          (parameter_count result.outer.now)
          (drop 1 written.now.terms.now)
    }
{
    let trait_id = relations.tables.evidence(whole).trait_id;
    scope.items.family(trait_id, index).unwrap()
}

/// Adds a clause to the range of the bound that is being read.
fn limit(relations: &mut Relations, mut longer: Regions, placeholder: OriginId)
    requires longer { longer.end ≤ relations.old.tables.regions }
    requires placeholder { HasOrigin relations.old.tables placeholder }
    ensures { Grows relations.old.tables relations.new.tables }
{
    while !longer.is_empty() {
        if let Some(origin) = relations.pop_longer(&mut longer) {
            relations.tables.push_opened((origin, placeholder));
        }
    }
}

fn family_source(
    relations: &mut Relations,
    scope: &Scope<'_>,
    whole: EvidenceId,
    family: Family<'_>,
    instance: Instance,
    own: Instance,
) -> Source
    requires serves { Serves scope.now relations.old.tables }
    requires whole { HasEvidence relations.old.tables whole }
    requires instance { IsInstance relations.old.tables instance }
    requires shows { Shows relations.old.tables whole (Some family.outer.now.path.id) }
    requires own { IsInstance relations.old.tables own × EndsWith instance own family }
    requires family { IsFamilyOf (reach scope.now) family }
    requires room { IsApplied relations.old.tables instance family }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsSource relations.new.tables result }
    ensures complete {
        Implements
          (world relations.new.tables)
          relations.new.tables.rows family.item.now.path.id result
    }
{
    match relations.tables.evidence(whole).source {
        Source::Impl(id, of_impl) => {
            if scope.items.items().is_returned_impl(id) {
                return Source::Other;
            }
            let Some(hidden) = relations.hidden_impl(scope, family, id) else {
                return Source::Other;
            };
            Source::Impl(hidden, hidden_instance(relations, scope, id, of_impl, own))
        }
        Source::Opaque(origin) => opaque_family(
            relations,
            scope,
            family,
            instance,
            own,
            origin,
            whole,
            IdRange::empty(),
        ),
        Source::Applied {
            origin,
            root,
            arguments,
        } => opaque_family(
            relations, scope, family, instance, own, origin, root, arguments,
        ),
        _ => Source::Other,
    }
}

fn fix_family(relations: &mut Relations, found: Option<Regions>) -> IdRange<key::Argument>
    requires { IfSome found (λ it. (it.end ≤ relations.old.tables.regions)) }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.arguments }
    ensures fixes {
        (trait : ℕ)
        → AllFix
            (world relations.new.tables)
            relations.new.tables.rows trait result.start result.end
    }
{
    let Some(value) = found else {
        return IdRange::empty();
    };
    let first = relations
        .tables
        .push_argument(Argument::Fixed(FAMILY_TYPE, value));
    relations.tables.arguments_since(first)
}

/// The outer impl's arguments, and then the family's own. `of_impl` may go on with a method's.
fn hidden_instance(
    relations: &mut Relations,
    scope: &Scope<'_>,
    outer: ItemId,
    mut of_impl: Instance,
    own: Instance,
) -> Instance
    requires serves { Serves scope.now relations.old.tables }
    requires of_impl { IsInstance relations.old.tables of_impl }
    requires own { IsInstance relations.old.tables own }
    requires outer { IsImpl (reach scope.now) outer }
    requires room {
        HasRoom of_impl (parameters_of (seen scope.now) outer) (lifetimes_of (seen scope.now) outer)
    }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsInstance relations.new.tables result }
    ensures room {
        HasRoom result
          (parameters_of (seen scope.now) outer + (own.arguments.end - own.arguments.start))
          (lifetimes_of (seen scope.now) outer + (own.lifetimes.end - own.lifetimes.start))
    }
    ensures other { result.is_own ≡ false }
    ensures joins {
        Joins relations.old.tables.rows relations.new.tables.rows of_impl
          (parameters_of (seen scope.now) outer)
          own result
    }
{
    let generics = scope.items.item(outer).generics();
    let lifetimes = of_impl
        .lifetimes
        .split_front(generics.lifetimes().len() as u32);
    let arguments = of_impl
        .arguments
        .split_front(generics.parameters().len() as u32);

    let start = extend_arguments(relations, arguments, 0).start();
    let end = extend_arguments(relations, own.arguments, 0).end();
    Instance::new(
        relations.concat(lifetimes, own.lifetimes),
        IdRange::new(start, end),
    )
}

/// The solver never sees the types in a family's own lifetime bounds, so one may be defined by itself.
fn take_fuel(relations: &mut Relations, limits: &EffortConfig) -> bool
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures depth { IsTrue result → relations.old.families.depth + 1 < 2 ^ 32 }
{
    let fuel = match relations.families.depth {
        0 => limits.max_goal_types(),
        depth if depth < limits.search_depth() => relations.families.fuel,
        _ => relations.families.fuel.min(1),
    };
    if fuel == 0 {
        return false;
    } else if fuel == 1 {
        relations.report(Error::EndlessType);
    }
    relations.families.fuel = fuel - 1;
    fuel > 1
}

/// An associated type that a `dyn` leaves open outlives what its arguments do. Only a `where` can name one.
/// So does a generic one of a returned `impl Trait`.
pub fn hidden_type(relations: &mut Relations, id: EvidenceId) -> Regions
    requires { HasEvidence relations.old.tables id }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let instance = relations.tables.evidence(id).of;
    let types = type_regions(relations, instance);
    relations.concat(instance.lifetimes, types)
}

pub fn type_regions(relations: &mut Relations, instance: Instance) -> Regions
    requires { IsInstance relations.old.tables instance }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let (mut all, mut arguments) = (IdRange::empty(), instance.arguments);
    while let Some(argument) = arguments.pop_front() {
        let more = relations.argument_regions(argument);
        all = relations.concat(all, more);
    }
    all
}

fn type_count(scope: &Scope<'_>, typed: Option<Ty>) -> usize
    requires { IfSome typed (HasValue scope.now.table.now) }
    ensures { result ≡ types_in scope.now.table.now typed }
{
    match typed {
        Some(written) => scope.table.children_at(written).len() - 1,
        None => 0,
    }
}

/// Whether a child of a bound with this head is a binding of a witness, and not of a type.
pub fn fixes_witness(scope: &Scope<'_>, home: Home<'_>, bound: Head, child: Ty) -> bool
    requires known { KnowsHead (reach scope.now) bound }
    requires has { Has home.table.now child }
    ensures {
        (missing trait : ℕ)
        → bound_trait bound ≡ Some trait
        → IsBindingOf
            (seen scope.now)
            home.table.now home.generics.now missing trait child
        → IsTrue result
        → EndsInWitness (seen scope.now) home.table.now home.generics.now child
          × BindsWitness (seen scope.now) home.table.now home.generics.now trait child
    }
{
    let (table, mut outer, mut binding) = (home.table, bound, child);
    while let (Head::Binding(index), &[value]) = (
        table.head_at(binding),
        table.children_at(binding),
    )
        && let Head::Bound { trait_id, .. } = outer
        && let Some((of_trait, inner)) = scope.part_bound(trait_id, index)
    {
        if !matches!(table.head_at(value), Head::Binding(_)) {
            return true;
        }
        (outer, binding) = (scope.head(of_trait, inner), value);
    }
    false
}

pub fn fixes_any_witness(scope: &Scope<'_>, bound: Ty) -> bool
    requires { Has scope.now.table.now bound }
{
    let home = scope.home();
    let head = scope.head(home, bound);
    for &child in scope.table.children_at(bound) {
        if fixes_witness(scope, home, head, child) {
            return true;
        }
    }
    false
}

fn has_parameter_under_binder(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    let mut walk = Preorder::new((ty, false));
    while let Some((part, is_under)) = walk.next() {
        let head = table.head_at(part);
        if is_under && matches!(head, Head::Parameter(_)) {
            return true;
        }
        walk.enter_with(table.children_at(part), is_under || head.binds_lifetimes());
    }
    false
}

/// Whether a function type or a bound in it mentions a lifetime that is bound around it.
fn has_lifetime_under_binder(table: &Table, ty: Ty) -> bool
    requires has { Has table.now ty }
    requires small { ty.index ≤ 4294967295 }
{
    let mut walk = Preorder::new((ty, 0u64));
    while let Some((part, outside)) = walk.next() {
        let inside = outside + table.head_at(part).binds_lifetimes() as u64;
        if inside > 0
            && table.lifetimes_at(part).iter().any(
                |it| matches!(it, Lifetime::HigherRanked { depth, .. } if *depth as u64 >= inside),
            )
        {
            return true;
        }
        walk.enter_with(table.children_at(part), inside);
    }
    false
}
