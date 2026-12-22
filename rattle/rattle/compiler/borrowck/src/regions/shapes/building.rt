// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a shape from those of its parts.

ghost { from Rattle.borrowck.specs.Ids.Rows use len };
ghost {
  from Rattle.borrowck.specs.Ids.Tables use AddsAmong, AreAmong, Grows, IsPlaced, IsRegion, IsShape
};
ghost { from Rattle.known.specs.Scopes use reach, seen };
ghost { from Rattle.known.specs.World use IsData, lifetimes_of, parameters_of };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::roles::{Role, Shared};
use super::{Implied, Placed, Position, Shape, pointee_len};
use crate::context::Scope;
use crate::ids::{ImpliedId, PositionId, key};
use crate::range::{IdRange, successor};
use crate::regions::Region;
use crate::tables::Tables;
use base::{Id, ItemId, SmallVec};
use types::{DropUse, Head, Lifetime, Outlives, Ty, Variance};

impl Tables {
    /// The shape of an entry whose parts have these shapes.
    pub(super) fn compound(&mut self, scope: &Scope<'_>, ty: Ty, parts: &[Shape]) -> Shape
        requires ty { Has scope.now.table.now ty }
        requires parts { All (IsShape self.old) parts.now }
        requires count { length parts.now ≡ length (node_at scope.now.table.now ty).children }
        ensures grows { Grows self.old self.new }
        ensures valid { IsShape self.new result }
    {
        let (mut has_lifetimes, mut has_applied) = (
            !scope.table.lifetimes_at(ty).is_empty(),
            false,
        );
        for part in parts {
            has_lifetimes |= part.has_lifetimes;
            has_applied |= part.has_applied;
        }

        let (start, from_end, of_parts) = self.place(scope, ty, parts);
        let pointee = pointee_len(scope.table.head_at(ty), parts);
        let shared = self.push_lifetimes(scope, ty, pointee, of_parts);
        let positions = self.positions_since(start);
        let placed = from_front(self, positions, from_end.as_slice());
        Shape {
            positions,
            implied: self.bounds_of(scope, ty, positions, placed.as_slice()),
            has_lifetimes,
            has_applied,
            shared,
        }
    }

    /// The same for an entry with one part, as most are.
    pub(super) fn around(&mut self, scope: &Scope<'_>, ty: Ty, part: Shape) -> Shape
        requires ty { Has scope.now.table.now ty }
        requires part { IsShape self.old part }
        requires count { length (node_at scope.now.table.now ty).children ≡ 1 }
        ensures grows { Grows self.old self.new }
        ensures valid { IsShape self.new result }
    {
        let (next, mut of_part) = (self.next_position(), Shared::none());
        let start = self.place_part(scope, ty, 0, part, next, &mut of_part);
        let pointee = pointee_len(scope.table.head_at(ty), &[part]);
        let shared = self.push_lifetimes(scope, ty, pointee, of_part);
        let positions = self.positions_since(start);
        let placed = Placed {
            shape: part,
            offset: positions.len() - part.len(),
        };
        Shape {
            positions,
            implied: self.bounds_of(scope, ty, positions, &[placed]),
            has_lifetimes: part.has_lifetimes || !scope.table.lifetimes_at(ty).is_empty(),
            has_applied: part.has_applied,
            shared,
        }
    }

    #[inline]
    fn bounds_of(
        &mut self,
        scope: &Scope<'_>,
        ty: Ty,
        whole: IdRange<key::Position>,
        parts: &[Placed],
    ) -> IdRange<key::Implied>
        requires ty { Has scope.now.table.now ty }
        requires ids { whole.end ≤ self.old.positions }
        requires lifetimes { length (node_at scope.now.table.now ty).lifetimes ≤ len whole }
        requires parts { All (IsPlaced self.old (len whole)) parts.now }
        requires count { length parts.now ≡ length (node_at scope.now.table.now ty).children }
        ensures grows { Grows self.old self.new }
        ensures among { AreAmong self.new.implied result.start result.end (len whole) }
    {
        let first = inherit_all(self, whole, parts);
        self.add_implied(scope, ty, whole, parts);
        self.implied_since(first)
    }

    fn push_lifetimes(
        &mut self,
        scope: &Scope<'_>,
        ty: Ty,
        pointee: u32,
        mut shared: Shared,
    ) -> Shared
        requires { Has scope.now.table.now ty }
        ensures grows { Grows self.old self.new }
        ensures count {
            self.new.positions ≡ self.old.positions
              + length (node_at scope.now.table.now ty).lifetimes
        }
    {
        let lifetimes = scope.table.lifetimes_at(ty);
        let binders = scope.table.head_at(ty).binds_lifetimes() as u32;
        for pushed in 0..lifetimes.len() {
            let index = lifetimes.len() - 1 - pushed;
            let role = Role::of(scope, ty, index);
            self.push_lifetime(lifetimes[index], role, binders, pointee);
            shared.note(role);
        }
        shared
    }

    /// Adds the parts' positions from the last part on, and gives where they begin. Each part comes
    /// with the number of positions behind it.
    fn place(
        &mut self,
        scope: &Scope<'_>,
        ty: Ty,
        parts: &[Shape],
    ) -> (PositionId, SmallVec<Placed>, Shared)
        requires ty { Has scope.now.table.now ty }
        requires parts { All (IsShape self.old) parts.now }
        requires count { length parts.now ≡ length (node_at scope.now.table.now ty).children }
        ensures grows { Grows self.old self.new }
        ensures start { result.0 ≤ self.new.positions }
        ensures placed { All (IsPlaced self.new (self.new.positions - result.0)) result.1 }
        ensures count { length result.1 ≡ length parts.now }
    {
        let count = scope.table.children_at(ty).len();
        let (mut start, mut placed) = (self.next_position(), SmallVec::new());
        let mut shared = Shared::none();
        for pushed in 0..count {
            let index = count - 1 - pushed;
            let (shape, offset) = (parts[index], self.positions_since(start).len());
            start = self.place_part(scope, ty, index, shape, start, &mut shared);
            placed.push(Placed { shape, offset });
        }
        (start, placed, shared)
    }

    /// Gives where the type's positions begin now.
    #[inline]
    fn place_part(
        &mut self,
        scope: &Scope<'_>,
        ty: Ty,
        index: usize,
        part: Shape,
        start: PositionId,
        shared: &mut Shared,
    ) -> PositionId
        requires ty { Has scope.now.table.now ty }
        requires index { index < length (node_at scope.now.table.now ty).children }
        requires few { index < 2 ^ 32 }
        requires part { IsShape self.old part }
        requires start { start ≤ self.old.positions }
        ensures grows { Grows self.old self.new }
        ensures start { result ≤ self.new.positions }
        ensures count {
            self.new.positions - result ≡ self.old.positions - start + len part.positions
        }
    {
        if part.len() == 0 {
            return start;
        }
        let role = Role::of(scope, ty, scope.table.lifetimes_at(ty).len() + index);
        let is_binder = scope.table.head_at(ty).binds_lifetimes();
        let next = self.next_position();
        if start == next
            && part.positions.end() == next
            && !is_binder
            && role.can_share(part.shared)
        {
            *shared = part.shared.under(role, part.len());
            return part.positions.start();
        }
        self.append(part, role, is_binder);
        shared.note(role);
        start
    }

    fn append(&mut self, part: Shape, role: Role, is_binder: bool)
        requires { IsShape self.old part }
        ensures grows { Grows self.old self.new }
        ensures count { self.new.positions ≡ self.old.positions + len part.positions }
    {
        for offset in 0..part.len() {
            let inner = part
                .shared
                .apply(offset, self.position(part.positions.at(offset)));
            let binders = if is_binder {
                successor(inner.binders)
            } else {
                inner.binders
            };
            self.push_position(Position {
                role: role.around(inner.role),
                binders,
                ..inner
            });
        }
    }

    fn inherit(&mut self, whole: IdRange<key::Position>, part: Placed)
        requires { IsPlaced self.old (len whole) part }
        ensures grows { Grows self.old self.new }
        ensures adds { AddsAmong self.old.implied self.new.implied (len whole) }
    {
        for index in 0..part.shape.implied.len() {
            let row = self.implied(part.shape, index);
            let moved = Implied {
                longer: Id::new(row.longer.index() + part.offset),
                shorter: Id::new(row.shorter.index() + part.offset),
                behind: row.behind,
                is_own: row.is_own,
            };
            self.push_implied(moved, whole);
        }
    }

    fn add_implied(
        &mut self,
        scope: &Scope<'_>,
        ty: Ty,
        whole: IdRange<key::Position>,
        parts: &[Placed],
    )
        requires ty { Has scope.now.table.now ty }
        requires ids { whole.end ≤ self.old.positions }
        requires lifetimes { length (node_at scope.now.table.now ty).lifetimes ≤ len whole }
        requires parts { All (IsPlaced self.old (len whole)) parts.now }
        requires count { length parts.now ≡ length (node_at scope.now.table.now ty).children }
        ensures grows { Grows self.old self.new }
        ensures adds { AddsAmong self.old.implied self.new.implied (len whole) }
    {
        match scope.head(scope.home(), ty) {
            Head::Reference(_) => {
                let pointee = IdRange::new(Id::new(1), Id::new(whole.len()));
                self.imply(whole, pointee, Some(0));
            }
            Head::Named(id) if whole.len() > 0 => self.add_declared(scope, id, whole, parts),
            _ => {}
        }
    }

    /// The bounds that an item declares.
    fn add_declared(
        &mut self,
        scope: &Scope<'_>,
        id: ItemId,
        whole: IdRange<key::Position>,
        parts: &[Placed],
    )
        requires item { IsData (reach scope.now) id }
        requires ids { whole.end ≤ self.old.positions }
        requires lifetimes { lifetimes_of (seen scope.now) id ≤ len whole }
        requires parts { All (IsPlaced self.old (len whole)) parts.now }
        requires count { parameters_of (seen scope.now) id ≤ length parts.now }
        ensures grows { Grows self.old self.new }
        ensures adds { AddsAmong self.old.implied self.new.implied (len whole) }
    {
        let home = scope.home_of(scope.items.item(id));
        for bound in scope.outlives(home) {
            match *bound {
                Outlives::Lifetime {
                    longer: Lifetime::Declared(longer),
                    shorter: Lifetime::Declared(shorter),
                } if longer != shorter => {
                    let declared = Implied {
                        longer: Id::new(longer),
                        shorter: Id::new(shorter),
                        behind: 0,
                        is_own: self.position_in(whole, longer).role.is_in_own_bounds,
                    };
                    self.push_implied(declared, whole);
                }
                Outlives::Type(longer, Lifetime::Declared(shorter)) => {
                    if let Head::Parameter(index) = scope.head(home, longer) {
                        self.imply_of_part(whole, parts[index as usize], Some(shorter));
                    }
                }
                Outlives::Type(longer, Lifetime::Static) => {
                    if let Head::Parameter(index) = scope.head(home, longer) {
                        self.imply_of_part(whole, parts[index as usize], None);
                    }
                }
                _ => {}
            }
        }
    }

    fn imply_of_part(&mut self, whole: IdRange<key::Position>, part: Placed, shorter: Option<u32>)
        requires whole { whole.end ≤ self.old.positions }
        requires part { IsPlaced self.old (len whole) part }
        requires shorter { IfSome shorter (λ it. it < len whole) }
        ensures grows { Grows self.old self.new }
        ensures adds { AddsAmong self.old.implied self.new.implied (len whole) }
    {
        let Placed { shape, offset } = part;
        let offsets = IdRange::new(Id::new(offset), Id::new(offset + shape.len()));
        self.imply(whole, offsets, shorter);
    }

    /// `offsets` are some of `whole`'s. A generic associated type counts once, with its arguments,
    /// and a reference has one row with what it points to.
    fn imply(
        &mut self,
        whole: IdRange<key::Position>,
        offsets: IdRange<key::Region>,
        shorter: Option<u32>,
    )
        requires whole { whole.end ≤ self.old.positions }
        requires offsets { offsets.end ≤ len whole }
        requires shorter { IfSome shorter (λ it. it < len whole) }
        ensures grows { Grows self.old self.new }
        ensures adds { AddsAmong self.old.implied self.new.implied (len whole) }
    {
        let mut rest = offsets;
        while let Some(longer) = rest.pop_front() {
            let position = self.position_in(whole, longer.index());
            let implied = Implied {
                longer,
                shorter: Id::new(shorter.unwrap_or(longer.index())),
                behind: position.pointee,
                is_own: position.role.is_in_own_bounds,
            };
            self.push_implied(implied, whole);
            let count = match position.fixed {
                Some(Region::Applied { count, .. }) => count,
                _ => position.pointee,
            };
            if count <= rest.len() {
                rest.split_front(count);
            } else {
                self.refuse();
            }
        }
    }

    /// The positions of a generic associated type at these arguments.
    pub(super) fn push_applied(
        &mut self,
        first: Region,
        lifetimes: &[Lifetime],
        types: &[Shape],
    ) -> IdRange<key::Position>
        requires first { IsRegion self.old first }
        requires types { All (IsShape self.old) types.now }
        ensures grows { Grows self.old self.new }
        ensures valid { result.end ≤ self.new.positions }
    {
        let role = Role::held(Variance::Invariant, DropUse::Uses);
        let start = self.next_position();
        for pushed in 0..types.len() {
            self.append(types[types.len() - 1 - pushed], role, false);
        }
        for pushed in 0..lifetimes.len() {
            self.push_lifetime(lifetimes[lifetimes.len() - 1 - pushed], role, 0, 0);
        }
        self.push_position(Position {
            fixed: Some(first),
            role,
            binders: 0,
            pointee: 0,
        });
        self.positions_since(start)
    }

    fn push_lifetime(&mut self, lifetime: Lifetime, role: Role, binders: u32, pointee: u32)
        ensures grows { Grows self.old self.new }
        ensures one { self.new.positions ≡ self.old.positions + 1 }
    {
        let fixed = match lifetime {
            Lifetime::HigherRanked { depth, index } => Some(Region::Bound { depth, index }),
            _ => None,
        };
        self.push_position(Position {
            fixed,
            role,
            binders,
            pointee,
        });
    }
}

/// The same parts from the first on, each with the number of positions before it.
fn from_front(
    tables: &Tables,
    whole: IdRange<key::Position>,
    from_end: &[Placed],
) -> SmallVec<Placed>
    requires { All (IsPlaced tables.now (len whole)) from_end.now }
    ensures placed { All (IsPlaced tables.now (len whole)) result }
    ensures count { length result ≡ length from_end.now }
{
    let mut placed = SmallVec::new();
    for pushed in 0..from_end.len() {
        let Placed { shape, offset } = from_end[from_end.len() - 1 - pushed];
        let offset = whole.len() - offset - shape.len();
        placed.push(Placed { shape, offset });
    }
    placed
}

/// A type implies what its parts do. Gives the first row of those bounds.
fn inherit_all(tables: &mut Tables, whole: IdRange<key::Position>, parts: &[Placed]) -> ImpliedId
    requires { All (IsPlaced tables.old (len whole)) parts.now }
    ensures grows { Grows tables.old tables.new }
    ensures within { AreAmong tables.new.implied result result 0 }
    ensures among { AreAmong tables.new.implied result (length tables.new.implied) (len whole) }
{
    let first = tables.next_implied();
    for part in parts {
        // The last part's rows can be shared, if they are the newest and no earlier part has any.
        let is_last = part.shape.len() > 0 && part.offset + part.shape.len() == whole.len();
        if is_last && part.shape.implied.end() == first && tables.next_implied() == first {
            return part.shape.implied.start();
        }
        tables.inherit(whole, *part);
    }
    first
}
