// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a function's lifetimes outlive which.
//!
//! Most functions have what their signature implies among their generics. A trait's method doesn't, since
//! its impls have to assume the very same, and their signatures may imply more. So both take it from the trait.

use super::escaping::count_of;
use super::outlives::pointed::related_as_pointer;
use super::outlives::{
    is_own_lifetime, lifetimes_implied_by_all_types, lifetimes_implied_by_signature,
    lifetimes_required_by_signature, mentioned_by, referent,
};
use super::{FunctionRef, OwnerRef, TypeRef};
use crate::{Head, Lifetime, Outlives};

impl FunctionRef<'_> {
    /// The pairs of lifetimes in which its contract assumes that the second outlives the first.
    pub fn related_lifetimes(self) -> Vec<(Lifetime, Lifetime)> {
        let mut pairs = Vec::new();
        for bound in self.item().generics().outlives() {
            if let Outlives::Lifetime { longer, shorter } = *bound {
                pairs.push((shorter, longer));
            }
        }

        if self.in_its_trait().is_none() && !self.is_of_closure() && !self.get().is_async() {
            add_behind_static(self.ty(), &mut pairs);
            for (ty, lifetime) in self.item().outliving_types() {
                if is_own_lifetime(self, lifetime) {
                    add_outliving(ty, lifetime, &mut pairs);
                }
            }
        }
        pairs.append(&mut related_as_pointer(self));
        if let Some(declared) = self.in_its_trait() {
            for pair in implied_in_trait(declared) {
                if let Some(own) = in_own_lifetimes(self, declared, pair) {
                    pairs.push(own);
                }
            }
        }
        pairs
    }
}

/// A `&'static T` in a signature implies that each of `T`'s lifetimes is `'static`.
fn add_behind_static(signature: TypeRef<'_>, pairs: &mut Vec<(Lifetime, Lifetime)>) {
    for ty in held_parts(signature.children().collect()) {
        if let Some((target, Lifetime::Static)) = referent(ty) {
            add_outliving(target, Lifetime::Static, pairs);
        }
    }
}

/// What `T: 'a` says of the lifetimes in `T`.
fn add_outliving(ty: TypeRef<'_>, shorter: Lifetime, pairs: &mut Vec<(Lifetime, Lifetime)>) {
    for part in held_parts(vec![ty]) {
        for &longer in part.lifetimes() {
            if shorter != longer && matches!(longer, Lifetime::Declared(_)) {
                pairs.push((shorter, longer));
            }
        }
    }
}

/// It leaves out what a pointer takes, and the arguments of a projection, which imply nothing.
fn held_parts<'a>(mut pending: Vec<TypeRef<'a>>) -> Vec<TypeRef<'a>> {
    let mut parts = Vec::new();
    while let Some(ty) = pending.pop() {
        if matches!(
            ty.head(),
            Head::Array | Head::Named(_) | Head::Reference(_) | Head::Tuple
        ) {
            parts.push(ty);
            pending.extend(ty.children());
        }
    }
    parts
}

/// Those in which a call picks either lifetime. An `async` method's body has its future's instead.
fn implied_in_trait(method: FunctionRef<'_>) -> Vec<(Lifetime, Lifetime)> {
    let mut pairs = Vec::new();
    if method.get().is_async() {
        return pairs;
    }
    // `outliving_in_call` has the trait's lifetimes that are behind a reference.
    for (shorter, longer) in all_implied(method) {
        if is_of_call(method, longer)
            || is_of_call(method, shorter)
                && !is_own_lifetime(method, longer)
                && lifetimes_required_by_signature(method).contains(&(shorter, longer))
        {
            pairs.push((shorter, longer));
        }
    }
    pairs
}

fn all_implied(method: FunctionRef<'_>) -> Vec<(Lifetime, Lifetime)> {
    let mut pairs = lifetimes_implied_by_signature(method);
    add_behind_static(method.ty(), &mut pairs);
    pairs
}

fn is_of_call(method: FunctionRef<'_>, lifetime: Lifetime) -> bool {
    is_own_lifetime(method, lifetime) && !method.is_picked_with_bounds(lifetime)
}

/// One of its trait's pairs, as a method names it. An impl may write a longer lifetime in a result, of which no
/// caller knows the same. So its own signature has to imply the pair too, unless it only renames the two.
fn in_own_lifetimes(
    method: FunctionRef<'_>,
    declared: FunctionRef<'_>,
    (shorter, longer): (Lifetime, Lifetime),
) -> Option<(Lifetime, Lifetime)> {
    let mut implied = lifetimes_implied_by_all_types(method);
    add_behind_static(method.ty(), &mut implied);
    for first in standing_for(method, declared, shorter) {
        for second in standing_for(method, declared, longer) {
            if implied.contains(&(first, second))
                || renames(method, first, declared, shorter)
                    && renames(method, second, declared, longer)
            {
                return Some((first, second));
            }
        }
    }
    None
}

/// What a method writes in the places of one of the lifetimes that its trait declares it with, and of no other.
fn standing_for(
    method: FunctionRef<'_>,
    declared: FunctionRef<'_>,
    written: Lifetime,
) -> Vec<Lifetime> {
    let (OwnerRef::Impl(owner), Lifetime::Declared(index)) = (method.owner(), written) else {
        return vec![written];
    };

    let mut found = Vec::new();
    if is_own_lifetime(declared, written) {
        for own in in_same_places(declared.ty(), method.ty(), written) {
            let replaced = in_same_places(method.ty(), declared.ty(), own);
            if is_own_lifetime(method, own) && count_of(&replaced, written) == replaced.len() {
                found.push(own);
            }
        }
    } else if let Some(header) = owner.implements()
        && let Some(own) = header.lifetimes().get(index as usize)
    {
        found.push(*own);
    }
    found
}

/// Whether `own` is nowhere else: not in a bound, nor where the trait has `Self` or an associated type.
fn renames(
    method: FunctionRef<'_>,
    own: Lifetime,
    declared: FunctionRef<'_>,
    written: Lifetime,
) -> bool {
    let places = in_same_places(declared.ty(), method.ty(), written);
    !matches!(method.owner(), OwnerRef::Impl(_))
        || !is_own_lifetime(declared, written)
        || count_of(&mentioned_by(method), own) == count_of(&places, own)
}

/// What `own` has in each place where `written` has this lifetime.
fn in_same_places(written: TypeRef<'_>, own: TypeRef<'_>, wanted: Lifetime) -> Vec<Lifetime> {
    let (mut found, mut pending) = (Vec::new(), vec![(written, own)]);
    while let Some((ty, other)) = pending.pop() {
        if ty.head() != other.head() {
            continue;
        }
        for position in 0..ty.lifetimes().len() {
            if matches!(ty.lifetimes().get(position), Some(it) if *it == wanted)
                && let Some(same) = other.lifetimes().get(position)
            {
                found.push(*same);
            }
        }
        for pair in ty.children().zip(other.children()) {
            pending.push(pair);
        }
    }
    found
}
