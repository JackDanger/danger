// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plain type has no unknown, `Error`, `DynTable` or lifetime of a `for<..>` around it, at any
//! depth. So a search for those can skip it, and changing the binders around it needs no copy.

ghost { from Rattle.types.specs.Table use Has };

use super::Inference;
use crate::{Head, Lifetime, Table, Ty};

/// For a type that is plain apart from its lifetimes.
#[derive(Clone, Copy)]
pub(super) struct Measure {
    /// How many types a copy would make.
    copy_size: u32,
    /// How many binders have to be around it.
    binders: u32,
}

impl Inference {
    /// Finds out which types are plain, up to this one.
    pub fn find_plain(&mut self, last: Ty)
        requires { Has self.old.table last }
        ensures { self.new ≡ self.old }
    {
        measure(&self.table, last, &mut self.measures);
    }

    /// It is false for a type that `find_plain` hasn't reached.
    #[inline]
    pub fn is_plain(&self, ty: Ty) -> bool {
        matches!(
            measure_of(&self.measures, ty),
            Some(Measure { binders: 0, .. })
        )
    }

    /// How many types a copy would make, if `find_plain` found it plain apart from its lifetimes.
    pub fn copy_size(&self, ty: Ty) -> Option<u32> {
        Some(measure_of(&self.measures, ty)?.copy_size)
    }

    /// Says whether it is plain. The caller then uses it in place of a copy, which `spent` still counts.
    #[inline]
    pub fn share_if_plain(&mut self, ty: Ty) -> bool
        ensures { self.new ≡ self.old }
    {
        let Some(
            Measure {
                copy_size,
                binders: 0,
            },
        ) = measure_of(&self.measures, ty)
        else {
            return false;
        };
        self.shared = self.shared.saturating_add(u64::from(copy_size));
        true
    }

    /// How many types have been made, or would have been with no sharing. This bounds a search.
    #[inline]
    pub fn spent(&self) -> u64 {
        self.shared.saturating_add(u64::from(self.count()))
    }
}

fn measure(table: &Table, last: Ty, measures: &mut Vec<Option<Measure>>)
    requires { Has table.now last }
{
    while measures.len() <= last.index() as usize {
        let next = from_children(table, Ty::from_index(measures.len() as u32), measures);
        measures.push(next);
    }
}

#[inline]
fn from_children(table: &Table, ty: Ty, measures: &[Option<Measure>]) -> Option<Measure>
    requires { Has table.now ty }
{
    let head = table.head_at(ty);
    if matches!(head, Head::Unknown(_) | Head::Error | Head::DynTable) {
        return None;
    }

    // A copy shares its leaves.
    let (lifetimes, children) = (table.lifetimes_at(ty), table.children_at(ty));
    let mut copy_size = u32::from(!lifetimes.is_empty() || !children.is_empty());
    let mut binders = binders_for(lifetimes);
    for &child in children {
        let part = measure_of(measures, child)?;
        copy_size = copy_size.saturating_add(part.copy_size);
        binders = binders.max(part.binders);
    }
    Some(Measure {
        copy_size,
        binders: binders.saturating_sub(u32::from(head.binds_lifetimes())),
    })
}

#[inline]
fn binders_for(lifetimes: &[Lifetime]) -> u32 {
    let mut binders = 0;
    for &lifetime in lifetimes {
        if let Lifetime::HigherRanked { depth, .. } = lifetime {
            binders = depth.saturating_add(1).max(binders);
        }
    }
    binders
}

#[inline]
fn measure_of(measures: &[Option<Measure>], ty: Ty) -> Option<Measure> {
    *measures.get(ty.index() as usize)?
}
