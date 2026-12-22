// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checking how many children a type has.

ghost {
  from Rattle.types.specs.Arity use
    HasAllChildren, HasChild, HasItsChildren, HasSubject, IsBound, has_result, least_children,
    least_made, left_out, parameters_in, parameters_needed
};
ghost { from Rattle.types.specs.Closure.Closed use HasItsParameters };
ghost { from Rattle.types.specs.Closure.Mentions use witness_of };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::{Head, Item, ItemKind, Part, Table, Ty};

impl Item {
    /// Whether it names only its own parameters.
    pub fn has_its_parameters(&self) -> bool
        ensures { IsTrue result ↔ HasItsParameters self.now }
    {
        self.table().parameters_needed() <= self.generics().parameters().len()
    }
}

impl Table {
    /// How many arguments its types need between them.
    pub fn parameters_needed(&self) -> usize
        ensures { result ≡ parameters_in self.now }
    {
        let mut needed = 0usize;
        for index in 0..self.len() {
            needed = needed.max(parameters_needed(self.head_at(Ty::from_index(index))));
        }
        needed
    }
}

#[inline]
fn parameters_needed(head: Head) -> usize
    ensures { result ≡ parameters_needed head }
{
    match head {
        Head::Parameter(index) => index as usize + 1,
        _ => 0,
    }
}

/// How many of its trait's parameters a bound has no argument for.
#[inline]
pub(crate) fn left_out(has_self: bool) -> usize
    ensures { result ≡ left_out has_self }
{
    if has_self { 1 } else { 2 }
}

pub(crate) fn has_all_children(table: &Table) -> bool
    ensures { IsTrue result ↔ HasAllChildren table.now }
{
    for index in 0..table.len() {
        if !has_its_children(table, Ty::from_index(index)) {
            return false;
        }
    }
    true
}

#[inline]
pub(crate) fn has_its_children(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
    ensures { IsTrue result ↔ HasItsChildren table.now ty }
{
    least_children(table.head_at(ty)) <= table.children_at(ty).len()
}

pub(crate) fn least_made(head: Head) -> usize
    ensures { result ≡ least_made head }
{
    match head {
        Head::Tuple => 0,
        Head::Closure(_) => 1,
        _ => least_children(head),
    }
}

impl Head {
    #[inline]
    pub fn least_children(self) -> usize
        ensures { result ≡ least_children self }
    {
        least_children(self)
    }
}

fn least_children(head: Head) -> usize
    ensures { result ≡ least_children head }
{
    match head {
        Head::Reference(_) | Head::Pointer { .. } | Head::Function { .. } => 1,
        Head::MaybeUninit | Head::Tuple | Head::Binding(_) => 1,
        Head::Part(_) | Head::BuiltIn(_) | Head::Apply(_) => 1,
        Head::Bound { has_self, .. } if has_self => 1,
        Head::Array => 2,
        _ => 0,
    }
}

pub(crate) fn is_bound(table: &Table, ty: Ty) -> bool
    ensures { IsTrue result → IsBound table.now ty }
{
    table.has(ty) && matches!(table.head_at(ty), Head::Bound { .. }) && has_child(table, ty)
}

pub(crate) fn has_result(table: &Table, kind: &ItemKind) -> bool
    ensures { result ≡ has_result table.now kind.now }
{
    match kind {
        ItemKind::Function(it) => table.has(it.ty()) && !table.children_at(it.ty()).is_empty(),
        _ => true,
    }
}

pub(crate) fn has_child(table: &Table, ty: Ty) -> bool
    ensures sound { IsTrue result → HasChild table.now ty }
    ensures complete { Has table.now ty → HasChild table.now ty → IsTrue result }
{
    table.has(ty) && !table.children_at(ty).is_empty()
}

pub(crate) fn has_subject(table: &Table, bound: Option<Ty>) -> bool
    ensures sound { IsTrue result → HasSubject table.now bound }
    ensures complete { HasAny table.now bound → HasSubject table.now bound → IsTrue result }
{
    let Some(ty) = bound else {
        return true;
    };
    has_child(table, ty) || table.has(ty) && !matches!(table.head_at(ty), Head::Bound { .. })
}

pub(crate) fn have_subjects(table: &Table, parts: &[Part]) -> bool
    ensures sound { IsTrue result → All (λ it. HasSubject table.now (witness_of it)) parts.now }
    ensures complete {
        All (λ it. HasAny table.now (witness_of it)) parts.now
        → All (λ it. HasSubject table.now (witness_of it)) parts.now
        → IsTrue result
    }
{
    for it in parts {
        if !has_subject(table, witness_of(it)) {
            return false;
        }
    }
    true
}

fn witness_of(part: &Part) -> Option<Ty>
    ensures { result ≡ witness_of part.now }
{
    match part {
        Part::Witness(bound) => Some(*bound),
        _ => None,
    }
}
