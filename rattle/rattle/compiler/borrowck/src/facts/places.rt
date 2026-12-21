// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals that a body's analyses follow, and the places in them.

ghost { from Rattle.borrowck.specs.Ids.Facts use FactsGrow, HasLocal, HasPlace };
ghost { from RattleLemmas.Options use IfSome };

use crate::facts::Facts;
use crate::ids::{AccessId, LocalId, PlaceId, key};
use crate::range::IdRange;
use crate::regions::Regions;
use base::Span;

/// Locals are numbered in the order that their scopes begin.
#[derive(Clone, Copy)]
pub struct Local {
    pub declared_at: Span,
    pub root: PlaceId,
    /// The one before it that is in scope wherever it is.
    pub outer: Option<LocalId>,
    pub scope: IdRange<key::Step>,
    pub last_access: Option<AccessId>,
}

/// How a place is reached from its parent. All the elements of an array are one place.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Projection {
    Root,
    Field(u32),
    Payload { variant: u32, index: u32 },
    Element,
    Deref(types::Access),
    RawDeref { is_mutable: bool },
}

impl Projection {
    /// Whether it leads to a value that the parent doesn't own.
    #[inline]
    pub fn is_indirect(self) -> bool {
        match self {
            Projection::Deref(access) =>
                !matches!(access, types::Access::Owning | types::Access::OwningPinned),
            Projection::RawDeref { .. } => true,
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Place {
    /// What the body calls it.
    pub source: body::Place,
    pub local: LocalId,
    /// A root is its own parent. Any other place has a greater id than its parent.
    pub parent: PlaceId,
    pub projection: Projection,
    /// The place before it in its bucket. A root is in none.
    pub earlier_in_bucket: Option<PlaceId>,
    /// Empty if its type has no lifetime.
    pub regions: Regions,

    pub is_mutable: bool,
    /// It is behind a `&` or a raw pointer, so borrowing it restricts nothing.
    pub is_aliased: bool,
}

impl Facts {
    pub fn declared_at(&self, place: PlaceId) -> Span
        requires { HasPlace self.now place }
    {
        self.local(self.place(place).local).declared_at
    }

    pub fn is_in_field(&self, inner: PlaceId) -> bool
        requires { HasPlace self.now inner }
    {
        let mut place = inner;
        loop {
            match self.place(place).projection {
                Projection::Root => return false,
                Projection::Field(_) | Projection::Payload { .. } => return true,
                _ => place = self.place(place).parent,
            }
        }
    }

    /// Whether `inner` is `outer`, or is reached from it.
    #[inline]
    pub fn is_prefix(&self, outer: PlaceId, inner: PlaceId) -> bool
        requires { HasPlace self.now inner }
    {
        let mut place = inner;
        while place.index() > outer.index() && self.place(place).parent != place {
            place = self.place(place).parent;
        }
        place == outer
    }

    #[inline]
    pub fn find_child(&self, parent: PlaceId, projection: Projection) -> Option<PlaceId>
        ensures { IfSome result (HasPlace self.now) }
    {
        let mut next = self.last_in_bucket(hash_of(parent, projection));
        while let Some(candidate) = next {
            let place = self.place(candidate);
            if place.parent == parent && place.projection == projection {
                break;
            }
            next = place.earlier_in_bucket;
        }
        next
    }

    pub fn add_child(
        &mut self,
        parent: PlaceId,
        projection: Projection,
        source: body::Place,
        regions: Regions,
    ) -> PlaceId
        requires parent { HasPlace self.old parent }
        requires source { source.field-0 < self.old.sources }
        requires regions { regions.end ≤ self.old.regions }
        ensures grows { FactsGrow self.old self.new }
        ensures valid { HasPlace self.new result }
    {
        let above = self.place(parent);
        let (is_mutable, is_aliased) = above.access_through(projection);
        let hash = hash_of(parent, projection);
        let earlier_in_bucket = self.last_in_bucket(hash);

        let child = self.push_place(Place {
            source,
            local: above.local,
            parent,
            projection,
            earlier_in_bucket,
            regions,
            is_mutable,
            is_aliased,
        });
        self.set_last_in_bucket(hash, child);
        child
    }

    #[inline]
    pub fn set_regions(&mut self, local: LocalId, regions: Regions)
        requires local { HasLocal self.old local }
        requires regions { regions.end ≤ self.old.regions }
        ensures { FactsGrow self.old self.new }
    {
        let root = self.local(local).root;
        let place = self.place(root);
        self.set_place(root, Place { regions, ..place });
    }

    #[inline]
    pub fn end_scope(&mut self, id: LocalId)
        requires { HasLocal self.old id }
        ensures { FactsGrow self.old self.new }
    {
        let local = self.local(id);
        let scope = IdRange::new(local.scope.start(), self.next_step());
        self.set_local(id, Local { scope, ..local });
    }
}

/// It spreads a place's fields and payloads, of which there may be many. Its other children are few.
#[inline]
fn hash_of(parent: PlaceId, projection: Projection) -> u32 {
    let field = match projection {
        Projection::Field(index) => index,
        Projection::Payload { variant, index } => variant.rotate_left(16) ^ index,
        _ => 0,
    };
    let key = (parent.index() as u64) * 0x1_0000_0000 + field as u64;
    (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) / 0x1_0000_0000) as u32
}

impl Place {
    /// Whether what a projection leads to is mutable, and whether it is aliased.
    fn access_through(self, projection: Projection) -> (bool, bool) {
        match projection {
            Projection::Deref(types::Access::Shared) => (false, true),
            Projection::Deref(_) => (self.is_mutable || !self.is_aliased, self.is_aliased),
            Projection::RawDeref { is_mutable } => (is_mutable, true),
            _ => (self.is_mutable, self.is_aliased),
        }
    }
}
