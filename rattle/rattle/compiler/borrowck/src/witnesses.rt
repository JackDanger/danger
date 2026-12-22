// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lifetimes that bounds and their witnesses tie together.
//!
//! The solver has picked every impl, so this only substitutes.

ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasEvidence, IsInstance, IsSource, general_of_source, impl_of_source, world
};
ghost { from Rattle.borrowck.specs.Internal.Known.Roles use AllFix };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    Fits, HasPart, IsOwnWitness, Serves, Shows, Supplies, shown_in
};
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use StartsLike };
ghost { from Rattle.known.specs.Scopes use CanRead, reach };
ghost { from Rattle.known.specs.World use IsImpl };
ghost { from Rattle.types.specs.Checks.Kinds use impl_shows, part_shows, shows };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IsSome };

pub mod bounds;
pub mod built_in;
pub mod declared;
pub mod evidence;
pub mod general;
pub mod headers;
pub mod instances;
pub mod kept;
pub mod lasting;
pub mod meeting;
pub mod promises;
pub mod range;
mod reading;
pub mod stored;
pub mod unconditional;
pub mod values;

use crate::context::{Home, Scope};
use crate::families::hidden_type;
use crate::ids::{EvidenceId, OriginId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::shapes::binder_count;
use crate::regions::terms::{Task, Term};
use crate::regions::{Argument, Instance, Regions, Relations};
use crate::signature::given::opaque_part;
use crate::witnesses::bounds::own_uncached;
use crate::witnesses::evidence::known_evidence;
use crate::witnesses::instances::{extend_arguments, trait_instance};
use crate::witnesses::promises::require_promises;
use base::ItemId;
use reading::{bound_of_part, header_of};
use types::{Head, Lifetime, Table, Ty};

/// A bound with its lifetimes filled in: what a witness shows, or has to.
#[derive(Clone, Copy)]
pub struct Evidence {
    pub trait_id: ItemId,
    /// The trait's arguments, from `Self` on. If they are under a `for<..>`, it has that binder.
    pub of: Instance,
    pub fixed: IdRange<key::Argument>,
    pub source: Source,
    /// What the types under each `for<..>` that was opened for this imply.
    pub opened: IdRange<key::Opened>,
}

#[derive(Clone, Copy)]
pub enum Source {
    Impl(ItemId, Instance),
    /// One of the function's own witnesses, or a part of one.
    Opaque(OriginId),
    /// The same, through at least one family or `for<..>`. `root` is the last witness on the way that
    /// has no arguments.
    Applied {
        origin: OriginId,
        root: EvidenceId,
        arguments: Regions,
    },
    /// `shown` is the same witness at other lifetimes of a `for<..>`, which was opened at `first`.
    General { shown: EvidenceId, first: OriginId },
    Pointer { output: Regions },
    Other,
}

/// The generic arguments of one use of an item, and the item or body that writes them.
#[derive(Clone, Copy)]
pub struct Written<'a> {
    pub home: Home<'a>,
    pub within: Instance,
    pub lifetimes: &'a [Lifetime],
    pub terms: &'a [Ty],
}

impl Relations {
    /// What a witness shows. This requires the bounds of each impl in it.
    pub fn evidence_of(
        &mut self,
        scope: &Scope<'_>,
        home: Home<'_>,
        witness: Ty,
        instance: Instance,
    ) -> EvidenceId
        requires serves { Serves scope.now self.old.tables }
        requires ids { IsInstance self.old.tables instance }
        requires reads { CanRead scope.now home witness }
        requires fits { Fits instance home witness }
        requires supplies { Supplies self.old.tables instance home witness }
        requires witness { IsSome (shown_in self.old.tables home witness) }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { HasEvidence self.new.tables result }
        ensures shows { Shows self.new.tables result (shown_in self.old.tables home witness) }
    {
        let term = Term {
            home,
            ty: witness,
            instance,
        };
        match known_evidence(self, scope, &term) {
            Some(known) => known,
            None => self.run(scope, Task::Evidence(term)).evidence(),
        }
    }

    /// What a witness shows of a supertrait, or of an associated type's bound.
    pub fn part_evidence(&mut self, scope: &Scope<'_>, whole: EvidenceId, index: u32) -> EvidenceId
        requires serves { Serves scope.now self.old.tables }
        requires ids { HasEvidence self.old.tables whole }
        requires part { (trait : ℕ) × HasPart self.old.tables whole index (Some trait) }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { HasEvidence self.new.tables result }
        ensures shows {
            (trait : Option ℕ)
            → HasPart self.old.tables whole index trait
            → Shows self.new.tables result trait
        }
    {
        self.run(scope, Task::PartEvidence(whole, index)).evidence()
    }
}

/// What the impl that is being checked shows. The scope is the impl's, or a member's.
pub fn own_impl_evidence(relations: &mut Relations, scope: &Scope<'_>, id: ItemId) -> EvidenceId
    requires serves { Serves scope.now relations.old.tables }
    requires known { IsImpl (reach scope.now) id }
    requires of_trait { IsSome (impl_shows (world relations.old.tables) id) }
    requires inside {
        StartsLike (world relations.old.tables) scope.now.table.now scope.now.generics.now id
    }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasEvidence relations.new.tables result }
    ensures shows { Shows relations.new.tables result (impl_shows (world relations.old.tables) id) }
{
    let instance = own_uncached(relations);
    let (home, bound) = header_of(scope, id);
    let (evidence, _) = relations.bound_in(scope, home, bound, instance, Holder::Statement);
    relations.tables.push_evidence(Evidence {
        source: Source::Impl(id, instance),
        ..evidence
    })
}

/// Requires the impl that is being checked to show one of its trait's bounds, for every lifetime
/// that the bound binds. It may also have to show the lifetime bounds of the bound's trait.
pub fn check_part(
    relations: &mut Relations,
    scope: &Scope<'_>,
    whole: EvidenceId,
    index: u32,
    witness: Ty,
    keeps_promises: bool,
)
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables whole }
    requires witness { IsOwnWitness scope.now witness }
    requires part {
        HasPart relations.old.tables whole index
          (shows (world relations.old.tables) scope.now.table.now scope.now.generics.now witness)
    }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let trait_id = relations.tables.evidence(whole).trait_id;
    let (home, bound) = bound_of_part(scope, trait_id, index);
    let instance = trait_instance(relations, scope, whole);
    let (wanted, placeholders) = relations.bound_in(
        scope,
        home,
        bound,
        instance,
        Holder::Placeholder,
    );

    let shown = read_own(relations, scope, witness, keeps_promises);
    relations.meet(scope, shown, wanted, placeholders);
}

fn read_own(
    relations: &mut Relations,
    scope: &Scope<'_>,
    witness: Ty,
    keeps_promises: bool,
) -> EvidenceId
    requires serves { Serves scope.now relations.old.tables }
    requires witness { IsOwnWitness scope.now witness }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasEvidence relations.new.tables result }
    ensures shows {
        Shows relations.new.tables result
          (shows (world relations.old.tables) scope.now.table.now scope.now.generics.now witness)
    }
{
    let within = Instance {
        reading: relations.stored.new_reading(),
        ..own_uncached(relations)
    };
    let shown = relations.evidence_of(scope, scope.home(), witness, within);
    if keeps_promises {
        require_promises(relations, scope, shown);
    }
    shown
}

/// For a witness that is no impl.
fn source_of_part(
    relations: &mut Relations,
    whole: EvidenceId,
    source: Source,
    index: u32,
) -> Source
    requires whole { HasEvidence relations.old.tables whole }
    requires source { IsSource relations.old.tables source × (impl_of_source source ≡ None) }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsSource relations.new.tables result × (impl_of_source result ≡ None) }
    ensures alone { general_of_source result ≡ None }
{
    match source {
        Source::Opaque(origin) => Source::Opaque(opaque_part(relations, origin, index, whole)),
        Source::Applied {
            origin,
            root,
            arguments,
        } => Source::Applied {
            origin: opaque_part(relations, origin, index, root),
            root,
            arguments,
        },
        Source::Pointer { output } => Source::Pointer { output },
        _ => Source::Other,
    }
}

fn copy_opened(relations: &mut Relations, opened: IdRange<key::Opened>)
    requires { opened.end ≤ relations.old.tables.opened }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut rest = opened;
    while let Some(id) = rest.pop_front() {
        let (longer, shorter) = relations.tables.opened(id);
        relations.tables.push_opened((longer, shorter));
    }
}

/// What the trait fixes in one of its supertraits, and then what a bound does.
fn fixed_in(
    relations: &mut Relations,
    by_bound: IdRange<key::Argument>,
    supertrait: u32,
    by_trait: IdRange<key::Argument>,
) -> IdRange<key::Argument>
    requires by_bound { by_bound.end ≤ relations.old.tables.arguments }
    requires by_trait { by_trait.end ≤ relations.old.tables.arguments }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.arguments }
    ensures fixes {
        (outer inner : ℕ)
        → part_shows (world relations.old.tables) outer supertrait ≡ Some inner
        → AllFix
            (world relations.old.tables)
            relations.old.tables.rows outer by_bound.start by_bound.end
        → AllFix
            (world relations.old.tables)
            relations.old.tables.rows inner by_trait.start by_trait.end
        → AllFix
            (world relations.new.tables)
            relations.new.tables.rows inner result.start result.end
    }
{
    let (start, mut rest) = (extend_arguments(relations, by_trait, 0).start(), by_bound);
    while let Some(id) = rest.pop_front() {
        if let Argument::FixedIn(index, inner) = relations.tables.argument(id)
            && index == supertrait
        {
            let argument = relations.tables.argument(inner);
            relations.tables.push_argument(argument);
        }
    }
    relations.tables.arguments_since(start)
}

fn type_as_shown(
    relations: &mut Relations,
    scope: &Scope<'_>,
    id: EvidenceId,
    index: u32,
) -> Regions
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables id }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let Evidence {
        trait_id,
        mut fixed,
        source,
        ..
    } = relations.tables.evidence(id);
    while let Some(argument) = fixed.pop_front() {
        if let Argument::Fixed(part, regions) = relations.tables.argument(argument)
            && part == index
        {
            return regions;
        }
    }
    if scope.part_bound(trait_id, index).is_some() {
        return IdRange::empty();
    }

    match source {
        Source::Opaque(witness) => {
            let origin = opaque_part(relations, witness, index, id);
            relations.single(origin)
        }
        Source::Applied {
            origin,
            root,
            arguments,
        } => {
            let family = opaque_part(relations, origin, index, root);
            relations.projection(family, arguments)
        }
        Source::Pointer { output } => output,
        _ => hidden_type(relations, id),
    }
}

/// Whether a checked impl meets a bound such as `for<'a> Lend<Item<'a> = ..>` with one of its own
/// witnesses. That witness can't be checked again, since it is now tied to the placeholders of the
/// impl's own bound.
fn is_forwarded(table: &Table, bound: Ty, written: &Written<'_>, witness: Ty) -> bool
    requires bound { Has table.now bound }
    requires witness { Has written.now.home.table.now witness }
{
    binder_count(table.head_at(bound)) > 0
        && written.within.is_checked
        && table.taken_at(bound) == 0
        && matches!(written.home.table.head_at(witness), Head::Parameter(_))
}
