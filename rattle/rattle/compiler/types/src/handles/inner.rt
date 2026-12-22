// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a struct's or an enum's fields may take from its bounds, as a field of type `T::Item` does.

use super::{BoundRef, DataRef, FamilyRef, HeadRef, ParameterRef, PartRef, TraitRef, TypeRef};
use crate::{Head, Item, ItemKind, LangItem, Origin, Parameter, Ty, Variance};
use base::ItemId;

/// An associated type or a witness inside one of a type's bounds, at any depth.
#[derive(Drop)]
pub struct InnerPart<'a> {
    /// Like `T-Item` or `T-Item-Hash`. No other part of the type has it.
    pub name: String,
    /// The index of the parameter that it is inside.
    pub parameter: usize,
    /// The witness that has it, counting the type's parameters and then its inner parts.
    pub owner: usize,
    /// Among that witness's parts.
    pub index: u32,
    /// Its trait, if it is a witness.
    pub of: Option<TraitRef<'a>>,
    /// For a generic associated type, which of the type's own lifetimes it is given.
    pub lifetime: Option<u32>,
}

/// A bound whose parts are still to be listed.
#[derive(Drop)]
struct Pending<'a> {
    of: TraitRef<'a>,
    position: usize,
    /// The name of the type that it is on.
    subject: String,
    /// Its trait, and those of the bounds that it is inside.
    traits: Vec<ItemId>,
}

impl Item {
    /// Whether it is a struct, an enum or an `impl Trait`'s real type whose fields may use a part of a witness.
    pub fn may_take_parts(&self) -> bool {
        let ItemKind::Type(definition) = self.kind() else {
            return false;
        };

        if definition.origin() == Origin::Derived {
            for index in 0..self.table().len() {
                if matches!(self.table().head_at(Ty::from_index(index)), Head::Part(_)) {
                    return true;
                }
            }
        }
        for index in 0..self.generics().parameters().len() {
            if self.takes_parts_of(index) {
                return true;
            }
        }
        false
    }

    /// A struct's or an enum's witness is invariant just if a field uses one of its parts.
    fn takes_parts_of(&self, parameter: usize) -> bool {
        let (generics, ItemKind::Type(definition)) = (self.generics(), self.kind()) else {
            return false;
        };
        let slot = generics.lifetimes().len().saturating_add(parameter);
        definition.origin() == Origin::Written
            && matches!(
                generics.parameters().get(parameter),
                Some(Parameter::Witness(_))
            )
            && definition.variances().get(slot).copied() == Some(Variance::Invariant)
    }
}

impl<'a> TypeRef<'a> {
    /// The associated types of the impls that its fields may take parts from, but for those `seen`.
    pub fn inner_types(self, seen: &mut Vec<ItemId>) -> Vec<TypeRef<'a>> {
        let (mut found, mut pending) = (Vec::new(), Vec::new());
        if let HeadRef::Named(it) = self.head_ref() {
            for (index, argument) in self.children().enumerate() {
                if it.item().get().takes_parts_of(index) {
                    pending.push(argument);
                }
            }
        }

        while let Some(witness) = pending.pop() {
            let Some(it) = witness.as_impl() else {
                continue;
            };
            for argument in witness.children() {
                pending.push(argument);
            }

            let id = it.implementation.item().id();
            if !seen.contains(&id) {
                seen.push(id);
                push_bound_types(it.bound, &mut found);
                for index in 0..it.bound.of.get().parts().len() {
                    if let Some((_, hidden)) = it.implementation.hidden_impl(index) {
                        push_bound_types(hidden.bound, &mut found);
                    }
                }
                for (_, inner) in it.implementation.witnesses() {
                    pending.push(inner);
                }
            }
        }
        found
    }
}

fn push_bound_types<'a>(bound: BoundRef<'a>, found: &mut Vec<TypeRef<'a>>) {
    for child in bound.ty.children() {
        if let (Head::Binding(_), Some(given)) = (child.head(), child.children().next()) {
            found.push(given);
        }
    }
}

impl<'a> DataRef<'a> {
    /// Each follows its owner. This reads no field, so every crate gets the same list.
    pub fn inner_parts(self) -> Vec<InnerPart<'a>> {
        let mut parts = Vec::new();
        let parameters = self.item().parameters();
        for (index, parameter) in parameters.iter().enumerate() {
            if let ParameterRef::Witness(bound) = parameter
                && self.item().get().takes_parts_of(index)
                && has_plain_parts(*bound)
            {
                let outermost = Pending {
                    of: bound.of,
                    position: index,
                    subject: name_of_parameter(*bound, &parameters),
                    traits: vec![bound.of.id()],
                };
                list_parts(
                    outermost,
                    parameters.len(),
                    &self.invariant_lifetimes(),
                    &mut parts,
                );
            }
        }
        parts
    }

    /// A field that gives a lifetime to an associated type makes it one of these.
    fn invariant_lifetimes(self) -> Vec<u32> {
        let (variances, mut found) = (self.get().variances(), Vec::new());
        for index in 0..self.item().generics().lifetimes().len() {
            if variances.get(index).copied() == Some(Variance::Invariant) {
                found.push(base::checked::to_u32(index));
            }
        }
        found
    }

    /// The parts of its witnesses that MIR has in its fields. That has none behind a pointer.
    pub fn parts_in_fields(self) -> Vec<TypeRef<'a>> {
        let mut found = Vec::new();
        if !self.item().get().may_take_parts() {
            return found;
        }

        for (_, fields) in self.variants() {
            for field in fields {
                let mut walk = field.parts();
                while let Some(ty) = walk.next() {
                    match ty.head() {
                        Head::Part(_) | Head::Apply(_) => found.push(ty),
                        Head::Reference(_) | Head::Pointer { .. } | Head::Function { .. } => {
                            walk.skip_children()
                        }
                        _ => {}
                    }
                }
            }
        }
        found
    }
}

/// An associated type that takes one lifetime is listed at each of these, without its bounds. This leaves out
/// any other generic one, bounds by an `unsafe trait` with methods, and the parts of a trait that is inside itself.
fn list_parts<'a>(
    outermost: Pending<'a>,
    first: usize,
    lifetimes: &[u32],
    parts: &mut Vec<InnerPart<'a>>,
) {
    let parameter = outermost.position;
    let mut pending = vec![outermost];

    while let Some(owner) = pending.pop() {
        let mut inside = Vec::new();
        for (index, part) in owner.of.parts().into_iter().enumerate().skip(1) {
            let (stem, of) = match part {
                _ if owner.of.leaves_out(index) => continue,
                PartRef::Type(name) => (format!("{}-{name}", owner.subject), None),
                PartRef::Witness(bound)
                    if bound.of.get().is_marker() || !bound.of.get().is_unsafe() => {
                    let subject = name_of_subject(bound, &owner);
                    let stem = format!("{subject}-{}", bound.of.item().name());
                    if has_plain_parts(bound) && !owner.traits.contains(&bound.of.id()) {
                        let mut traits = owner.traits.clone();
                        traits.push(bound.of.id());
                        inside.push(Pending {
                            of: bound.of,
                            position: first.saturating_add(parts.len()),
                            subject,
                            traits,
                        });
                    }
                    (stem, Some(bound.of))
                }
                PartRef::Family(family) if takes_one_lifetime(family) => {
                    for &lifetime in lifetimes {
                        let stem = format!("{}-{}", owner.subject, family.item().name());
                        let name = unused_name(stem, parts.as_slice());
                        parts.push(InnerPart {
                            name,
                            parameter,
                            owner: owner.position,
                            index: family.index(),
                            of: None,
                            lifetime: Some(lifetime),
                        });
                    }
                    continue;
                }
                _ => continue,
            };

            let name = unused_name(stem, parts.as_slice());
            parts.push(InnerPart {
                name,
                parameter,
                owner: owner.position,
                index: base::checked::to_u32(index),
                of,
                lifetime: None,
            });
        }
        inside.reverse();
        pending.append(&mut inside);
    }
}

fn takes_one_lifetime(family: FamilyRef<'_>) -> bool {
    family.has_type() && family.lifetime_count() == 1 && family.get().parameters().is_empty()
}

/// The parts of a `for<'a>` may mention its lifetime, and a function pointer's witness has none.
fn has_plain_parts(bound: BoundRef<'_>) -> bool {
    bound.binds == 0
        && !matches!(
            bound.of.item().lang(),
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce)
        )
}

fn name_of_parameter(bound: BoundRef<'_>, parameters: &[ParameterRef<'_>]) -> String {
    if let Head::Parameter(index) = bound.subject.head()
        && let Some(ParameterRef::Type(name)) = parameters.get(index as usize)
    {
        return String::from(*name);
    }
    String::from("type")
}

/// For a bound in the owner's trait.
fn name_of_subject(bound: BoundRef<'_>, owner: &Pending<'_>) -> String {
    if let Head::Part(index) = bound.subject.head()
        && let Some(PartRef::Type(name)) = owner.of.parts().get(index as usize)
    {
        return format!("{}-{}", owner.subject, *name);
    }
    owner.subject.clone()
}

/// A second `T-Item` is `T-Item-2`.
fn unused_name(stem: String, parts: &[InnerPart<'_>]) -> String {
    let (mut name, mut count) = (stem.clone(), 1usize);
    for part in parts {
        if part.name == name {
            count = count.saturating_add(1);
            name = format!("{stem}-{count}");
        }
    }
    name
}
