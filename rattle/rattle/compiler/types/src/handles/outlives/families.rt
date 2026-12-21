// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `G::Edges<'a>` implies `G: 'a`, if that is one of its provisos (`FamilyRef::provisos`).

use super::{is_own_lifetime, push_children, well_formed_parts};
use crate::handles::{
    BoundRef, FunctionRef, KindRef, OwnerRef, ParameterRef, PartRef, TraitRef, TypeRef,
};
use crate::{Head, Lifetime};
use base::checked::to_u32;

type Implied<'a> = Vec<(TypeRef<'a>, Lifetime)>;

/// The header's types that a trait's arguments are made of, each with that argument's index.
type Arguments<'a> = Vec<(u32, TypeRef<'a>)>;

impl<'a> BoundRef<'a> {
    /// What `outliving` has from generic associated types.
    pub fn outliving_by_families(self) -> Vec<(TypeRef<'a>, Lifetime)> {
        let mut found = Vec::new();
        for (ty, lifetime) in implied_by_children(self.ty) {
            if matches!(lifetime, Lifetime::HigherRanked { .. }) {
                found.push((ty, lifetime));
            }
        }
        found
    }

    /// The same, with the position of each lifetime among those that it binds.
    pub fn provisos(self) -> Vec<(TypeRef<'a>, u32)> {
        let mut found = Vec::new();
        for (ty, lifetime) in implied_by_children(self.ty) {
            if let Lifetime::HigherRanked { index, .. } = lifetime {
                found.push((ty, index));
            }
        }
        found
    }
}

/// What the generic associated types in these imply.
pub(super) fn implied_by_families<'a>(types: &[TypeRef<'a>]) -> Implied<'a> {
    let (mut all, mut implied) = (types.to_vec(), Vec::new());
    for outer in well_formed_parts(types.to_vec()) {
        push_children(&mut all, outer);
    }
    while let Some(ty) = all.pop() {
        match (ty.head(), ty.only_child()) {
            (Head::Part(_), Some(whole)) => all.push(whole),
            (Head::Apply(index), Some(witness)) => add_provisos(&mut implied, ty, index, witness),
            _ => {}
        }
    }
    implied
}

fn implied_by_children<'a>(ty: TypeRef<'a>) -> Implied<'a> {
    let mut types = Vec::new();
    push_children(&mut types, ty);
    implied_by_families(&types)
}

/// The same for the default that a method inherits. Its own signature has the impl's types in place of those.
pub(super) fn implied_by_default<'a>(method: FunctionRef<'a>) -> Option<Implied<'a>> {
    let items = method.item().items();
    let declared = items.find(items.get().inherited_default(method.id())?)?;
    let (OwnerRef::Impl(owner), KindRef::Function(default)) = (method.owner(), declared.kind())
    else {
        return None;
    };

    let (arguments, mut implied) = (arguments_of(owner.with_trait()?.bound.ty), Vec::new());
    for (longer, lifetime) in implied_by_children(default.ty()) {
        if is_own_lifetime(default, lifetime) {
            for ty in in_header(longer, &arguments) {
                implied.push((ty, as_inherited(lifetime, default, method)?));
            }
        }
    }
    Some(implied)
}

/// Both have their own lifetimes last.
fn as_inherited(
    own: Lifetime,
    default: FunctionRef<'_>,
    method: FunctionRef<'_>,
) -> Option<Lifetime> {
    let Lifetime::Declared(index) = own else {
        return None;
    };
    let later = to_u32(default.item().generics().lifetimes().len()).checked_sub(index)?;
    let all = to_u32(method.item().generics().lifetimes().len());
    Some(Lifetime::Declared(all.checked_sub(later)?))
}

fn add_provisos<'a>(
    implied: &mut Implied<'a>,
    applied: TypeRef<'a>,
    index: u32,
    witness: TypeRef<'a>,
) {
    if let Some((of, arguments)) = &shown_by(witness)
        && let Some(family) = of.family(index)
    {
        for (longer, position) in family.provisos() {
            if let Some(lifetime) = applied.lifetimes().get(position as usize) {
                for ty in in_header(longer, arguments) {
                    implied.push((ty, *lifetime));
                }
            }
        }
    }
}

/// For the witness of a header's bound, or a part of one. A `for<..>` bound's arguments aren't the header's.
fn shown_by<'a>(mut witness: TypeRef<'a>) -> Option<(TraitRef<'a>, Arguments<'a>)> {
    let mut route = Vec::new();
    while let Head::Part(index) = witness.head() {
        if !witness.lifetimes().is_empty() {
            return None;
        }
        witness = witness.only_child()?;
        route.push((witness, index));
    }
    let Head::Parameter(index) = witness.head() else {
        return None;
    };
    let ParameterRef::Witness(bound) = *witness.item().parameters().get(index as usize)? else {
        return None;
    };

    let (mut of, mut arguments) = (bound.of, arguments_of(bound.ty));
    while let Some((outer, part)) = route.pop() {
        let PartRef::Witness(inner) = *of.parts().get(part as usize)? else {
            return None;
        };
        arguments = inner_arguments(inner, outer, &arguments);
        of = inner.of;
    }
    Some((of, arguments))
}

fn arguments_of<'a>(bound: TypeRef<'a>) -> Arguments<'a> {
    let mut arguments = Vec::new();
    for ty in bound.children() {
        if !matches!(ty.head(), Head::Binding(_)) {
            arguments.push((to_u32(arguments.len()), ty));
        }
    }
    arguments
}

/// Those of a bound in a witness's trait, given that trait's.
fn inner_arguments<'a>(
    bound: BoundRef<'a>,
    witness: TypeRef<'a>,
    outer: &Arguments<'a>,
) -> Arguments<'a> {
    let mut arguments = Vec::new();
    for (index, written) in arguments_of(bound.ty) {
        if let Some(ty) = associated_type(written, witness) {
            arguments.push((index, ty));
        }
        let mut walk = written.parts();
        while let Some(part) = walk.next() {
            for ty in in_header(part, outer) {
                arguments.push((index, ty));
            }
        }
    }
    arguments
}

/// What one of a trait's parameters is made of.
fn in_header<'a>(written: TypeRef<'_>, arguments: &Arguments<'a>) -> Vec<TypeRef<'a>> {
    let mut found = Vec::new();
    for (index, ty) in arguments {
        if written.head() == Head::Parameter(*index) {
            found.push(*ty);
        }
    }
    found
}

/// A trait's own associated type, if a witness's header has it. A trait's last parameter is its own witness.
fn associated_type<'a>(written: TypeRef<'_>, witness: TypeRef<'a>) -> Option<TypeRef<'a>> {
    let last = to_u32(written.item().generics().parameters().len().checked_sub(1)?);
    if written.only_child()?.head() != Head::Parameter(last) {
        return None;
    }
    for ty in witness.item().types() {
        if ty.head() == written.head() && matches!(ty.only_child(), Some(it) if it.is(witness)) {
            return Some(ty);
        }
    }
    None
}
