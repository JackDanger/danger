// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The borrow checker never sees the search's witnesses, so each has to hold at any lifetimes.

use super::Search;
use base::checked::to_u32;
use base::{ItemId, SmallVec};
use std::collections::HashSet;
use traits::proved::is_narrow;
use types::{
    Head, Impl, Item, ItemKind, Items, Lifetime, Origin, Outlives, Parameter, Table, Ty, Variance,
};
use walk::Preorder;

impl<'a> Search<'a> {
    /// Apart from the witnesses that it rests on.
    pub(super) fn holds_at_any_lifetime(&mut self, witness: Ty) -> bool
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        match self.types.head(witness) {
            Head::Impl(id) => match self.constrained_by(id, witness) {
                Some(types) => self.are_static(&types) && self.has_general_premises(id, witness),
                None => false,
            },
            Head::Parameter(_) | Head::Part(_) => !self.types.depends_on_lifetimes(witness),
            _ => true,
        }
    }

    /// The types whose lifetimes matter to an impl, at this witness's arguments.
    fn constrained_by(&mut self, id: ItemId, witness: Ty) -> Option<Vec<Ty>>
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        let item = self.items.find(id)?;
        let types = constrained_types(self.items, item)?;
        if types.is_empty() {
            return Some(types);
        }

        let arguments = SmallVec::from_slice(self.types.children(witness));
        if item.table().parameters_needed() > arguments.len() {
            return None;
        }
        self.types
            .instantiate(item.table(), &types, arguments.as_slice())
    }

    /// A bound like `Guard<'static, T>: Send` is on a type that no value need have, so it implies nothing.
    fn has_general_premises(&self, id: ItemId, witness: Ty) -> bool {
        let Some(item) = self.items.find(id) else {
            return false;
        };
        let parameters = item.generics().parameters();
        for (parameter, &argument) in parameters.iter().zip(self.types.children(witness).iter()) {
            if let &Parameter::Witness(bound) = parameter
                && is_written(item)
                && names_a_lifetime(item.table(), bound)
                && self.types.depends_on_lifetimes(argument)
            {
                return false;
            }
        }
        true
    }

    fn are_static(&mut self, types: &[Ty]) -> bool
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        let (mut walk, mut closures) = (Preorder::over(types), HashSet::new());
        while let Some(part) = walk.next() {
            if !self.is_static(part) {
                return false;
            }
            walk.enter(self.types.children(part));

            if let Head::Closure(number) = self.types.head(part)
                && closures.insert(number)
            {
                let Some(captured) = self.captured_by(number) else {
                    return false;
                };
                walk.enter(&captured);
            }
        }
        true
    }

    /// Apart from its children, and from what it captures.
    fn is_static(&self, ty: Ty) -> bool {
        match self.types.head(ty) {
            Head::Parameter(index) => is_static_parameter(self.item, index as usize),
            Head::Closure(_) | Head::AsyncBlock(_) => has_static_parameters(self.item),
            Head::Part(_) => false,
            _ => self.types.lifetimes(ty).is_empty(),
        }
    }

    fn captured_by(&mut self, closure: u32) -> Option<Vec<Ty>>
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        let holder = *self.holders.get(&Head::Closure(closure))?;
        self.types
            .instantiate(&self.holdings.table, &holder.types, &self.parameters)
    }
}

/// The types of an impl whose lifetimes matter to it. It is `None` if it relates two lifetimes.
fn constrained_types(items: &Items, item: &Item) -> Option<Vec<Ty>> {
    let (table, mut found) = (item.table(), Vec::new());
    let ItemKind::Impl(it) = item.kind() else {
        return None;
    };
    // A derived impl asks only what its type does.
    if !is_written(item) {
        return Some(found);
    }

    let header = it.implements()?;
    if !table.has(header) || is_narrow(table, header) {
        found.push(header);
    }

    // A bound like `T: Gives<Out = U>` ties lifetimes together without naming one.
    for parameter in item.generics().parameters() {
        if let &Parameter::Witness(bound) = parameter {
            found.extend_from_slice(arguments_of(table, bound)?);
        }
    }

    for &bound in item.generics().outlives() {
        match bound {
            _ if is_types_own(items, table, it, bound) => {}
            Outlives::Type(ty, _) => found.push(ty),
            Outlives::Lifetime { .. } => return None,
        }
    }
    Some(found)
}

/// A bound's arguments and bindings, after its subject. It is `None` if one is a lifetime.
fn arguments_of(table: &Table, bound: Ty) -> Option<&[Ty]> {
    if !table.has(bound) || !table.lifetimes_at(bound).is_empty() {
        return None;
    }
    table.children_at(bound).get(1..)
}

fn is_written(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Impl(it) if it.origin() == Origin::Written)
}

fn names_a_lifetime(table: &Table, ty: Ty) -> bool {
    !table.has(ty) || table.any_part(ty, |part| !table.lifetimes_at(part).is_empty())
}

/// Whether the impl's type has this bound itself, as one with a field `&'a T` has `T: 'a`.
fn is_types_own(items: &Items, table: &Table, it: &Impl, bound: Outlives) -> bool {
    let self_ty = it.self_ty();
    if table.has(self_ty)
        && let Head::Named(id) = table.head_at(self_ty)
        && let Some(named) = items.find(id)
        && let Some(own) = by_position(
            table.lifetimes_at(self_ty),
            table.children_at(self_ty),
            bound,
        )
    {
        return named.generics().outlives().contains(&own) && can_shorten(named, own);
    }
    false
}

/// Subtyping can shorten a value's `T`, so `T: 'a` stands only if it can shorten `'a` too.
fn can_shorten(named: &Item, bound: Outlives) -> bool {
    let (Outlives::Lifetime { shorter, .. } | Outlives::Type(_, shorter)) = bound;
    let (ItemKind::Type(definition), Lifetime::Declared(index)) = (named.kind(), shorter) else {
        return false;
    };
    matches!(definition.variances().get(index as usize), Some(Variance::Covariant))
}

/// Restates a bound on a type's arguments as one on its parameters, with which its table starts.
fn by_position(lifetimes: &[Lifetime], types: &[Ty], bound: Outlives) -> Option<Outlives> {
    Some(match bound {
        Outlives::Type(ty, shorter) => {
            let position = types.iter().position(|it| *it == ty)?;
            Outlives::Type(
                Ty::from_index(to_u32(position)),
                declared_for(lifetimes, shorter)?,
            )
        }
        Outlives::Lifetime { longer, shorter } => Outlives::Lifetime {
            longer: declared_for(lifetimes, longer)?,
            shorter: declared_for(lifetimes, shorter)?,
        },
    })
}

fn declared_for(arguments: &[Lifetime], argument: Lifetime) -> Option<Lifetime> {
    let position = arguments.iter().position(|it| *it == argument)?;
    Some(Lifetime::Declared(to_u32(position)))
}

fn has_static_parameters(item: &Item) -> bool {
    for index in 0..item.generics().parameters().len() {
        if !is_static_parameter(item, index) {
            return false;
        }
    }
    true
}

/// A witness or a constant has no lifetime of its own.
fn is_static_parameter(item: &Item, index: usize) -> bool {
    let generics = item.generics();
    match generics.parameters().get(index) {
        Some(Parameter::Type(_)) => {
            let bound = Outlives::Type(Ty::from_index(to_u32(index)), Lifetime::Static);
            generics.outlives().contains(&bound)
        }
        Some(_) => true,
        None => false,
    }
}
