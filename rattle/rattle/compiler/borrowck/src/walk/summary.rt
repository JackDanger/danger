// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a body's types the checker has to look into. Most have no lifetime, and it skips them.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes };
ghost { from Rattle.types.specs.Ranges use count };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };

use crate::context::Scope;
use crate::regions::shapes::finding::is_value_of_impl;
use std::marker::Model;
use types::{Head, Item, ItemKind, Items, Lifetime, Parameter, Table, Ty};
use walk::Preorder;

const HAS_LIFETIME: u8 = 1;

const IS_GENERIC: u8 = 2;
/// An impl, a struct or a family in it has a bound that may ask something of a lifetime.
const HAS_BOUND: u8 = 4;
/// It has a lifetime other than that of an outermost reference, or implies a bound on a type parameter.
const IS_DEEP: u8 = 8;

#[derive(Drop)]
pub struct Summary {
    /// For each entry of the body's table.
    flags: Vec<u8>,
    ghost invariant: {
        ⊤
    },
}

impl Model for Summary {
    ghost Value = { ℕ };

    ghost Summary = {
        λ flags. length flags
    };
}

impl Summary {
    pub fn new() -> Self {
        Summary { flags: Vec::new() }
    }

    /// A type's parts come before it, so one pass is enough.
    pub fn fill(&mut self, scope: &Scope<'_>)
        ensures { self.new ≡ count scope.now.table.now }
    {
        self.clear();
        for index in 0..scope.table.len() {
            let flags = self.compute(scope, Ty::from_index(index));
            self.push(flags);
        }
    }

    fn clear(&mut self)
        ensures { self.new ≡ 0 }
    {
        self.flags.clear();
    }

    #[inline]
    fn push(&mut self, flags: u8)
        ensures { self.new ≡ self.old + 1 }
    {
        self.flags.push(flags);
    }

    #[inline]
    pub fn has_lifetime(&self, ty: Ty) -> bool
        requires { ty.index < self.now }
    {
        self.of(ty) & HAS_LIFETIME != 0
    }

    /// Whether it has neither a lifetime nor a type parameter.
    #[inline]
    pub fn is_closed(&self, ty: Ty) -> bool
        requires { ty.index < self.now }
    {
        self.of(ty) == 0
    }

    /// Whether these types and witnesses have no lifetime, and ask for no bound on one.
    #[inline]
    pub fn are_plain(&self, terms: &[Ty]) -> bool
        requires { All (λ ty. ty.index < self.now) terms.now }
    {
        self.of_all(terms) & (HAS_LIFETIME | HAS_BOUND) == 0
    }

    /// Whether it has no lifetime, and implies no bound on a type parameter.
    #[inline]
    pub fn asks_nothing(&self, ty: Ty) -> bool
        requires { ty.index < self.now }
    {
        self.of(ty) & (HAS_LIFETIME | IS_DEEP) == 0
    }

    /// The same, but for the lifetime of an outermost reference.
    #[inline]
    pub fn is_shallow(&self, ty: Ty) -> bool
        requires { ty.index < self.now }
    {
        self.of(ty) & IS_DEEP == 0
    }

    #[inline]
    fn of(&self, ty: Ty) -> u8
        requires { ty.index < self.now }
    {
        self.flags[ty.index() as usize]
    }

    #[inline]
    fn of_all(&self, terms: &[Ty]) -> u8
        requires { All (λ ty. ty.index < self.now) terms.now }
    {
        let mut flags = 0;
        for term in terms {
            flags |= self.of(*term);
        }
        flags
    }

    fn compute(&self, scope: &Scope<'_>, ty: Ty) -> u8
        requires has { Has scope.now.table.now ty }
        requires next { ty.index ≡ self.now }
    {
        let parts = self.of_all(scope.table.children_at(ty));
        let has_lifetime = parts & HAS_LIFETIME != 0 || !scope.table.lifetimes_at(ty).is_empty();

        parts
            | match scope.head(scope.home(), ty) {
                Head::Reference(_) if parts & HAS_LIFETIME == 0 => HAS_LIFETIME,
                _ if has_lifetime => HAS_LIFETIME | IS_DEEP,
                Head::Part(_) if is_value_of_impl(scope.table, ty) => HAS_LIFETIME | IS_DEEP,
                Head::Apply(_) => HAS_BOUND,
                Head::Parameter(_) => IS_GENERIC,
                Head::Impl(id) | Head::Named(id)
                    if parts & IS_GENERIC != 0
                        && !scope.items.item(id).generics().outlives().is_empty() => {
                    HAS_BOUND | IS_DEEP
                }
                Head::Impl(id)
                    if parts == IS_GENERIC
                        && header_may_ask(scope.items.items(), scope.items.item(id)) => {
                    HAS_BOUND
                }
                Head::Impl(id) | Head::Named(id)
                    if !scope.table.children_at(ty).is_empty()
                        && bounds_name_a_lifetime(scope.items.item(id)) => { HAS_BOUND }
                _ => 0,
            }
    }
}

/// Whether a function takes its references at any lifetimes, however short.
pub fn takes_any_lifetimes(function: &Item, signature: Ty) -> bool
    requires types { HasItsTypes function.now }
    requires signature { Has function.now.table signature }
{
    let table = function.table();
    for parameter in table.children_at(signature) {
        if matches!(
            table.lifetimes_at(*parameter).first(),
            Some(Lifetime::Static)
        ) || matches!(table.head_at(*parameter), Head::Part(_))
        {
            return false;
        }
    }
    !bounds_name_a_lifetime(function)
        && function.generics().outlives().is_empty()
        && (function.generics().parameters().is_empty() || !table.mentions_family_at(signature))
}

fn bounds_name_a_lifetime(item: &Item) -> bool
    requires { HasItsTypes item.now }
{
    for parameter in item.generics().parameters() {
        if matches!(parameter, Parameter::Witness(bound) if names_a_lifetime(item.table(), *bound))
        {
            return true;
        }
    }
    false
}

pub fn has_plain_header(item: &Item) -> bool
    requires { HasItsTypes item.now }
{
    match item.kind() {
        ItemKind::Impl(it) =>
            matches!(it.implements(), Some(bound) if !names_a_lifetime(item.table(), bound)),
        _ => false,
    }
}

/// Whether an impl's header may ask something of a type argument, as `Kept<T>` does if it needs `T: 'static`.
fn header_may_ask(items: &Items, item: &Item) -> bool
    requires { HasItsTypes item.now }
{
    let ItemKind::Impl(it) = item.kind() else {
        return true;
    };
    let Some(header) = it.implements() else {
        return true;
    };
    let (table, mut parts) = (item.table(), Preorder::new(header));
    while let Some(part) = parts.next() {
        let children = table.children_at(part);
        if !table.lifetimes_at(part).is_empty()
            || (!children.is_empty() && may_bound_arguments(items, table.head_at(part)))
        {
            return true;
        }
        parts.enter(children);
    }
    false
}

fn may_bound_arguments(items: &Items, head: Head) -> bool {
    match head {
        Head::Named(id) =>
            matches!(items.find(id), Some(it) if !it.generics().outlives().is_empty()),
        Head::Impl(_) => true,
        _ => false,
    }
}

fn names_a_lifetime(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    let mut parts = Preorder::new(ty);
    while let Some(part) = parts.next() {
        if !table.lifetimes_at(part).is_empty() {
            return true;
        }
        parts.enter(table.children_at(part));
    }
    false
}
