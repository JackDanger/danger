// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types of `for<..>` bounds.
//!
//! Under `for<'a> &'a T: IntoIterator`, `Item` is a different type at each lifetime. So on the way
//! from an associated type to such a bound's witness, the `Part` that is taken from that witness has
//! a lifetime for each that the bound binds. A witness that isn't inside such a type may have none.

ghost { from Rattle.types.specs.Table use Has };

use crate::inference::any_is_bound;
use crate::{Head, Table, Ty};

impl Table {
    /// How many lifetimes a part of this bound's witness is taken at. The `for` in
    /// `for<'a> Lend<Item<'a> = &'a u8>` doesn't count, since only the binding depends on it.
    #[inline]
    pub fn taken_at(&self, bound: Ty) -> u32
        requires { Has self.now bound }
    {
        match self.head_at(bound) {
            Head::Bound { binds, .. } if binds > 0 && has_bound_argument(self, bound) => binds,
            _ => 0,
        }
    }
}

fn has_bound_argument(table: &Table, bound: Ty) -> bool
    requires { Has table.now bound }
{
    for &child in table.children_at(bound) {
        if !matches!(table.head_at(child), Head::Binding(_)) && has_bound_lifetime(table, child) {
            return true;
        }
    }
    any_is_bound(table.lifetimes_at(bound))
}

fn has_bound_lifetime(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    table.any_part(ty, |part| any_is_bound(table.lifetimes_at(part)))
}
