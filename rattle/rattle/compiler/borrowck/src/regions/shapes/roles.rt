// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a type uses a lifetime or a part.

ghost { from Rattle.borrowck.specs.Ids.Tables use IsShape };
ghost { from Rattle.types.specs.Table use Has, node_at };

use crate::context::Scope;
use crate::regions::shapes::{Implied, Position, Shape};
use crate::regions::unheld::{Generic, is_uncaptured};
use crate::tables::Tables;
use base::ItemId;
use types::{Access, Definition, DropUse, Head, Lifetime, Origin, Ty, Variance};

#[derive(Clone, Copy)]
pub struct Role {
    pub variance: Variance,
    pub drop_use: DropUse,
    /// A closure holds only its captures, and a returned `impl Trait + 'a` only `'a`.
    pub is_held: bool,
    /// Whether the `'a` of such a returned type stands for it.
    pub is_replaced: bool,
    /// The same, to that function's callers. The function itself can't use its promise.
    pub is_replaced_outside: bool,
    /// Whether only the outermost type replaces it, so that it still counts in that type's own bounds.
    pub is_in_own_bounds: bool,
}

impl Role {
    /// The role of an entry's lifetime or part, counting the lifetimes first.
    pub fn of(scope: &Scope<'_>, ty: Ty, index: usize) -> Role
        requires ty { Has scope.now.table.now ty }
        requires index {
            index < length (node_at scope.now.table.now ty).lifetimes
              + length (node_at scope.now.table.now ty).children
        }
    {
        let (variance, drop_use) = match scope.head(scope.home(), ty) {
            Head::Named(id) => {
                let definition = scope.definition_at(ty, id);
                let drop_use = definition.drop_uses()[index];
                let is_replaced = is_replaced_by(definition.promised(), index);
                let is_replaced_outside = is_replaced_by(
                    promised_outside(scope, id, definition),
                    index,
                );
                return Role {
                    variance: definition.variances()[index],
                    drop_use,
                    is_held: !is_replaced
                        && may_be_held(scope, ty, index, definition.origin(), drop_use),
                    is_replaced,
                    is_replaced_outside,
                    is_in_own_bounds: is_replaced_outside,
                };
            }
            Head::Reference(access) => {
                let is_fixed = matches!(access, Access::Unique | Access::Pinned);
                let variance = if index > 0 && is_fixed {
                    Variance::Invariant
                } else {
                    Variance::Covariant
                };
                (
                    variance,
                    if matches!(access, Access::Owning | Access::OwningPinned) {
                        DropUse::Drops
                    } else {
                        DropUse::Ignores
                    },
                )
            }
            Head::Pointer { is_mutable: true } => (Variance::Invariant, DropUse::Ignores),
            Head::Function { .. } if index > 0 => (Variance::Contravariant, DropUse::Ignores),
            Head::Pointer { .. } | Head::Function { .. } | Head::MaybeUninit => {
                (Variance::Covariant, DropUse::Ignores)
            }
            Head::Bound { .. } => (Variance::Invariant, DropUse::Uses),
            _ => (Variance::Covariant, DropUse::Drops),
        };
        Role::held(variance, drop_use)
    }

    #[inline]
    pub fn held(variance: Variance, drop_use: DropUse) -> Role {
        Role {
            variance,
            drop_use,
            is_held: true,
            is_replaced: false,
            is_replaced_outside: false,
            is_in_own_bounds: false,
        }
    }

    pub fn around(self, inner: Role) -> Role {
        let variance = match (self.variance, inner.variance) {
            (Variance::Covariant, other) | (other, Variance::Covariant) => other,
            (Variance::Contravariant, Variance::Contravariant) => Variance::Covariant,
            _ => Variance::Invariant,
        };
        let drop_use = if self.drop_use == DropUse::Drops {
            inner.drop_use
        } else {
            self.drop_use
        };
        Role {
            variance,
            drop_use,
            is_held: self.is_held && inner.is_held,
            is_replaced: self.is_replaced || inner.is_replaced,
            is_replaced_outside: self.is_replaced_outside || inner.is_replaced_outside,
            is_in_own_bounds: self.is_replaced_outside && inner.is_held,
        }
    }
}

/// How a shape's roles differ from those in the rows that it shares with its last part.
#[derive(Clone, Copy)]
pub struct Shared {
    /// This many of its rows are invariant, from the first on.
    invariant: u32,
    /// And a drop ignores this many.
    ignored: u32,
    may_be_in_own_bounds: bool,
}

impl Shared {
    #[inline]
    pub fn none() -> Shared {
        Shared {
            invariant: 0,
            ignored: 0,
            may_be_in_own_bounds: false,
        }
    }

    /// For rows that are added in this role.
    #[inline]
    pub fn note(&mut self, role: Role) {
        self.may_be_in_own_bounds |= role.is_replaced_outside;
    }

    /// For a type that has all these rows as a part in this role.
    #[inline]
    pub fn under(self, role: Role, rows: u32) -> Shared {
        let (is_invariant, is_ignored) = (
            role.variance == Variance::Invariant,
            role.drop_use == DropUse::Ignores,
        );
        Shared {
            invariant: if is_invariant { rows } else { self.invariant },
            ignored: if is_ignored { rows } else { self.ignored },
            may_be_in_own_bounds: false,
        }
    }

    #[inline]
    pub fn apply(self, row: u32, position: Position) -> Position
        ensures { result.fixed ≡ position.fixed }
    {
        let mut role = position.role;
        if row < self.invariant {
            role.variance = Variance::Invariant;
        }
        if row < self.ignored {
            role.drop_use = DropUse::Ignores;
        }
        Position { role, ..position }
    }
}

impl Role {
    /// Whether [`Shared::under`] can say what it makes of a part's roles.
    #[inline]
    pub fn can_share(self, part: Shared) -> bool {
        self.is_held
            && !self.is_replaced
            && !self.is_replaced_outside
            && !part.may_be_in_own_bounds
            && self.variance != Variance::Contravariant
            && self.drop_use != DropUse::Uses
    }
}

impl Shape {
    /// Whether a caller may meet this bound by what a returned `impl Trait + 'a` promises, and not show it.
    #[inline]
    pub fn may_skip(self, tables: &Tables, bound: Implied) -> bool
        requires { IsShape tables.now self }
    {
        let offset = bound.longer.index();
        offset < self.len()
            && tables.position_of(self, offset).role.is_replaced_outside
            && !bound.is_own
    }
}

/// A function has its own version of the types that it returns, which promises nothing.
#[inline]
fn promised_outside(scope: &Scope<'_>, id: ItemId, definition: &Definition) -> Option<Lifetime> {
    match definition.origin() {
        Origin::Derived => scope.items.items().promised_by(id),
        _ => definition.promised(),
    }
}

#[inline]
fn is_replaced_by(promised: Option<Lifetime>, index: usize) -> bool {
    match promised {
        Some(Lifetime::Declared(own)) => own as usize != index,
        other => other.is_some(),
    }
}

#[inline]
fn may_be_held(scope: &Scope<'_>, ty: Ty, index: usize, origin: Origin, drop_use: DropUse) -> bool
    requires { Has scope.now.table.now ty }
{
    match (
        origin,
        index.checked_sub(scope.table.lifetimes_at(ty).len()),
    ) {
        (Origin::Closure(_), _) => drop_use == DropUse::Drops,
        (Origin::Coroutine(_), Some(part)) => {
            !is_uncaptured(scope, scope.table, ty, Generic::Parameter(part))
        }
        (Origin::Coroutine(_), None) => {
            !is_uncaptured(scope, scope.table, ty, Generic::Lifetime(index))
        }
        _ => true,
    }
}
