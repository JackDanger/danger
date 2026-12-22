// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that the types in a header, or under an opened `for<..>`, imply.

ghost { from Rattle.borrowck.specs.Ids.Rows use len };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin, HasRegion };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Serves };
ghost { from Rattle.known.specs.Scopes use reach, seen };
ghost { from Rattle.known.specs.World use KnowsHead, least_lifetimes };

use crate::context::Scope;
use crate::ids::{OriginId, RegionId};
use crate::origins::Holder;
use crate::regions::{Region, Regions, Relations, Shortcuts};
use limits::LIFETIMES_TO_SKIP_FLOWS;
use types::{Head, Lifetime, Outlives};

impl Relations {
    #[cold]
    pub(super) fn note_lifetime_bounds(&mut self, scope: &Scope<'_>, head: Head, lifetimes: Regions)
        requires serves { Serves scope.now self.old.tables }
        requires ids { lifetimes.end ≤ self.old.tables.regions }
        requires known { KnowsHead (reach scope.now) head }
        requires count { least_lifetimes (seen scope.now) head ≤ len lifetimes }
        ensures { Grows self.old.tables self.new.tables }
    {
        let Head::Named(id) = head else {
            return;
        };
        // A closure can have many bounds, and it relies on them only where it has a `self`.
        if scope.items.find_local(id).is_some() {
            return;
        }
        for bound in scope.outlives(scope.home_of(scope.items.item(id))) {
            if let Outlives::Lifetime {
                longer: Lifetime::Declared(longer),
                shorter: Lifetime::Declared(shorter),
            } = *bound
            {
                self.note(lifetimes.at(longer), lifetimes.at(shorter));
            }
        }
    }

    #[cold]
    pub(super) fn note_part_bounds(
        &mut self,
        scope: &Scope<'_>,
        head: Head,
        lifetimes: Regions,
        index: usize,
        part: Regions,
        may_chain: bool,
    )
        requires serves { Serves scope.now self.old.tables }
        requires lifetimes { lifetimes.end ≤ self.old.tables.regions }
        requires part { part.end ≤ self.old.tables.regions }
        requires known { KnowsHead (reach scope.now) head }
        requires count { least_lifetimes (seen scope.now) head ≤ len lifetimes }
        ensures { Grows self.old.tables self.new.tables }
    {
        match head {
            Head::Reference(_) if may_chain => self.note_pointee(part, lifetimes.at(0)),
            Head::Reference(_) => self.note_all(part, lifetimes.at(0)),
            Head::Named(id) => {
                let home = scope.home_of(scope.items.item(id));
                for bound in scope.outlives(home) {
                    if let Outlives::Type(longer, Lifetime::Declared(shorter)) = *bound
                        && matches!(home.table.head_at(longer), Head::Parameter(it) if it as usize == index)
                    {
                        self.note_all(part, lifetimes.at(shorter));
                    }
                }
            }
            _ => {}
        }
    }

    /// Notes a `T: 'static` that the type declares of this part.
    pub(super) fn note_static_part(
        &mut self,
        scope: &Scope<'_>,
        head: Head,
        index: usize,
        part: Regions,
    )
        requires { part.end ≤ self.old.tables.regions }
        ensures { Grows self.old.tables self.new.tables }
    {
        if needs_static(scope, head, index) {
            let forever = self.tables.static_origin();
            self.note_outliving(part, forever);
        }
    }

    fn note_all(&mut self, longer: Regions, id: RegionId)
        requires longer { longer.end ≤ self.old.tables.regions }
        requires id { HasRegion self.old.tables id }
        ensures { Grows self.old.tables self.new.tables }
    {
        if let Region::Origin(shorter) = self.tables.region(id) {
            self.note_outliving(longer, shorter);
        }
    }

    fn note_outliving(&mut self, mut longer: Regions, shorter: OriginId)
        requires longer { longer.end ≤ self.old.tables.regions }
        requires shorter { HasOrigin self.old.tables shorter }
        ensures { Grows self.old.tables self.new.tables }
    {
        while !longer.is_empty() {
            if let Some(origin) = self.pop_held(&mut longer) {
                self.tables.push_opened((origin, shorter));
            }
        }
    }

    /// The same, but what is behind an inner reference only has to outlive that one.
    fn note_pointee(&mut self, pointee: Regions, id: RegionId)
        requires pointee { pointee.end ≤ self.old.tables.regions }
        requires id { HasRegion self.old.tables id }
        ensures { Grows self.old.tables self.new.tables }
    {
        let Region::Origin(shorter) = self.tables.region(id) else {
            return;
        };
        let (mut rest, mut inner) = (pointee, self.take_noted(pointee.start()));
        while !rest.is_empty() {
            let first = rest.start();
            if let Some(origin) = self.pop_held(&mut rest) {
                self.tables.push_opened((origin, shorter));
            }
            let behind = noted_behind(&mut inner, first);
            if behind > 0 && behind <= rest.len() {
                rest.split_front(behind);
                self.shortcuts = Shortcuts::Taken;
            }
        }
        if self.is_link(id, pointee) {
            self.noted_references.push((id, pointee.len()));
        }
    }

    /// Those from this region on, with the first of them last.
    fn take_noted(&mut self, start: RegionId) -> Vec<(RegionId, u32)>
        ensures { self.new.tables ≡ self.old.tables }
    {
        let mut taken = Vec::new();
        while let Some(&row) = self.noted_references.last()
            && row.0 >= start
        {
            self.noted_references.pop();
            taken.push(row);
        }
        taken
    }

    /// Whether bounds can chain through a reference that comes just before many regions.
    fn is_link(&self, id: RegionId, pointee: Regions) -> bool
        requires { HasRegion self.now.tables id }
    {
        pointee.len() > LIFETIMES_TO_SKIP_FLOWS
            && pointee.start().index().checked_sub(1) == Some(id.index())
            && !self.unheld.contains(id)
            && matches!(self.tables.region(id), Region::Origin(it) if !matches!(self.tables.holder(it), Holder::Placeholder))
    }

    fn note(&mut self, longer: RegionId, shorter: RegionId)
        requires longer { HasRegion self.old.tables longer }
        requires shorter { HasRegion self.old.tables shorter }
        ensures { Grows self.old.tables self.new.tables }
    {
        if let Region::Origin(first) = self.tables.region(longer)
            && let Region::Origin(second) = self.tables.region(shorter)
        {
            self.tables.push_opened((first, second));
        }
    }
}

fn needs_static(scope: &Scope<'_>, head: Head, parameter: usize) -> bool {
    let Head::Named(id) = head else {
        return false;
    };
    let Some(item) = scope.items.find(id) else {
        return false;
    };
    let (table, bounds) = (item.table(), item.generics().outlives());
    for index in 0..bounds.len() {
        if let Outlives::Type(longer, Lifetime::Static) = bounds[index]
            && table.has(longer)
            && matches!(table.head_at(longer), Head::Parameter(it) if it as usize == parameter)
        {
            return true;
        }
    }
    false
}

/// How many regions were noted behind this one. It drops the rows up to it.
fn noted_behind(noted: &mut Vec<(RegionId, u32)>, region: RegionId) -> u32 {
    while let Some(&(reference, behind)) = noted.last()
        && reference <= region
    {
        noted.pop();
        if reference == region {
            return behind;
        }
    }
    0
}
