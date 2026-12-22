// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a closure asks its maker for, in place of a bound with a side that the maker can't name.

ghost { from Rattle.borrowck.specs.Ids.Closures use InheritsFrom };

use super::{ClosureBounds, to_shared};
use crate::Subject;
use crate::ids::OriginId;
use crate::origins::static_origin;
use crate::regions::Relations;
use crate::signature::{Unmet, lifetime_of};
use types::Lifetime;
use walk::Preorder;

impl ClosureBounds {
    /// Says whether the maker can be asked for bounds that imply this one, and adds those to `assumed`.
    pub fn try_add_stronger(
        &mut self,
        relations: &Relations,
        bound: Unmet,
        assumed: &mut Vec<(Subject, Lifetime)>,
    ) -> bool
        requires regions { self.old.regions.end ≤ relations.now.tables.regions }
        requires inherits { InheritsFrom self.old.inherited self.old }
        ensures regions { self.new.regions.end ≤ relations.now.tables.regions }
        ensures inherits {
            (self.new.inherited ≡ self.old.inherited) × InheritsFrom self.new.inherited self.new
        }
    {
        let shorter = self.shared_above(relations, bound.shorter);
        let mut origins = Preorder::new(bound.longer);
        while let Some(origin) = origins.next() {
            if relations.is_known(origin, bound.shorter) {
                continue;
            }

            let longer = self.shared_below(relations, origin);
            if self.try_add(
                relations,
                Unmet {
                    longer,
                    shorter,
                    ..bound
                },
            ) {
                assumed.push((relations.subject(longer), lifetime_of(shorter)));
            } else if !relations.enter_arguments(&mut origins, origin) {
                return false;
            }
        }
        true
    }

    /// A shortest lifetime that outlives `origin` and that the maker can name. For one that the closure binds,
    /// that is `'static`, unless a parameter implies another, as `&'scope Scope<'env>` does.
    fn shared_above(&self, relations: &Relations, origin: OriginId) -> OriginId
        requires { self.now.regions.end ≤ relations.now.tables.regions }
    {
        if self.is_shared(relations, origin) {
            return origin;
        }
        let (mut named, mut shortest) = (relations.tables.named_origins(), static_origin());
        while let Some(other) = named.pop_front() {
            if relations.is_known(other, origin)
                && relations.is_known(shortest, other)
                && self.is_shared(relations, other)
            {
                shortest = other;
            }
        }
        shortest
    }

    /// For an associated type that the maker can't name, a longest lifetime that bounds it and that the
    /// maker can. Otherwise, or if there is none, it is `origin`.
    fn shared_below(&self, relations: &Relations, origin: OriginId) -> OriginId
        requires { self.now.regions.end ≤ relations.now.tables.regions }
    {
        if self.is_shared(relations, origin)
            || matches!(relations.subject(origin), Subject::Lifetime(_))
        {
            return origin;
        }

        // The function's lifetimes come first. The closure's own may be those of brief borrows, so they
        // don't count once the function is seen to bound the type's arguments.
        let (mut named, mut longest, mut by_arguments) = (
            relations.tables.named_origins(),
            None,
            false,
        );
        while let Some(other) = named.pop_front() {
            let is_inherited = other.index() as usize <= self.inherited;
            if !relations.assumptions.has_chain(origin, other) {
                by_arguments |= is_inherited && relations.is_known(origin, other);
            } else if (is_inherited || !by_arguments)
                && !matches!(longest, Some(it) if !relations.is_known(other, it))
                && self.is_shared(relations, other)
            {
                longest = Some(other);
            }
        }
        longest.unwrap_or(origin)
    }

    fn is_shared(&self, relations: &Relations, origin: OriginId) -> bool
        requires { self.now.regions.end ≤ relations.now.tables.regions }
    {
        to_shared(relations, self.regions, self.inherited, origin).is_some()
    }
}
