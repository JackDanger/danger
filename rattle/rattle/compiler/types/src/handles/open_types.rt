// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that a `for<'a>` bound leaves open may be a different type at each `'a`. So may the
//! parameter of a generic method, if its bound names one of the trait's arguments.

use super::{BoundRef, FunctionRef, ParameterRef, PartRef, TraitRef, TypeRef};
use crate::{Head, Lifetime};
use base::checked::to_u32;

impl<'a> BoundRef<'a> {
    /// Whether it has such a type: in its arguments, in its trait, or in a bound that its trait has.
    pub fn has_types_by_lifetimes(self) -> bool {
        if self.binds == 0 {
            return false;
        }
        let (item, own) = (self.ty.item(), Varying::in_arguments(self, None));
        if !own.has_any() {
            return false;
        }
        if self.names_an_open_type() {
            return true;
        }

        // A route is the index of each part on the way.
        let (mut pending, mut fixed) = (vec![(self, Vec::new(), own)], Vec::new());
        for _ in 0..item.items().get().limits().max_implied_bounds {
            let Some((bound, outer, varying)) = pending.pop() else {
                return false;
            };
            if varying.is_in_a_methods_bound(bound.of) {
                return true;
            }
            add_fixed_routes(bound.ty, &outer, &mut fixed);

            for (index, part) in bound.of.parts().iter().enumerate().skip(1) {
                let mut route = outer.clone();
                route.push(to_u32(index));
                match part {
                    _ if fixed.contains(&route) || bound.of.leaves_out(index) => {}
                    PartRef::Type(_) => return true,
                    PartRef::Witness(inner) => {
                        let within = Varying::in_arguments(*inner, Some(&varying));
                        if within.has_any() {
                            pending.push((*inner, route, within));
                        }
                    }
                    PartRef::Family(_) => {}
                }
            }
        }
        true
    }

    /// Like `for<'a> <&'a T as IntoIterator>::Item: Drop`, or `F: for<'a> Runs<<A as Arg<'a>>::Out>`.
    fn names_an_open_type(self) -> bool {
        let mut walk = self.ty.parts();
        while let Some(part) = walk.next() {
            if is_taken_in_order(part, self.binds) {
                return true;
            }
        }
        false
    }
}

/// Whether it is a part of a witness, at each lifetime of the nearest `for<..>` in turn.
fn is_taken_in_order(ty: TypeRef<'_>, binds: u32) -> bool {
    let lifetimes = ty.lifetimes();
    if !matches!(ty.head(), Head::Part(_)) || lifetimes.len() != binds as usize {
        return false;
    }
    for (position, lifetime) in lifetimes.iter().enumerate() {
        if !matches!(*lifetime, Lifetime::HigherRanked { depth: 0, index } if index as usize == position)
        {
            return false;
        }
    }
    true
}

impl FunctionRef<'_> {
    /// Whether one of a method's own bounds names an associated type of its trait, or an argument
    /// other than `Self`. An example is the `A` of `Sum<A>`, in `fn sum<I: Iterator<Item = A>>`.
    pub fn has_bound_on_arguments(self, of: TraitRef<'_>) -> bool {
        let generics = of.item().generics();
        let (lifetimes, parameters) = (generics.lifetimes().len(), generics.parameters().len());
        for parameter in self.item().parameters().into_iter().skip(parameters) {
            let ParameterRef::Witness(bound) = parameter else {
                continue;
            };
            let mut walk = bound.ty.parts();
            while let Some(part) = walk.next() {
                if matches!(part.head(), Head::Parameter(index) if index > 0 && (index as usize) < parameters)
                {
                    return true;
                }
                for &lifetime in part.lifetimes() {
                    if matches!(lifetime, Lifetime::Declared(index) if (index as usize) < lifetimes)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }
}

impl<'a> TypeRef<'a> {
    /// The `'a` of `<P as Parse<'a>>::Out` or of a part of that, under `P: for<'x> Parse<'x>`.
    /// It is empty if a `for<..>` binds any of those lifetimes.
    pub fn taken_at(self) -> &'a [Lifetime] {
        let mut part = self;
        while matches!(part.head(), Head::Part(_)) {
            let lifetimes = part.lifetimes();
            match part.only_child() {
                Some(witness) if lifetimes.is_empty() => part = witness,
                _ if lifetimes.iter().any(|it| lifetime_varies(*it, None)) => break,
                _ => return lifetimes,
            }
        }
        &[]
    }
}

/// Whether each of a trait's arguments mentions a lifetime of the outermost bound's `for<..>`.
#[derive(Drop)]
struct Varying {
    lifetimes: Vec<bool>,
    types: Vec<bool>,
    /// If not, `types` may count an associated type that is fixed to something constant.
    is_exact: bool,
}

impl Varying {
    /// `outer` is for the trait that has the bound.
    fn in_arguments(bound: BoundRef<'_>, outer: Option<&Varying>) -> Varying {
        let (mut lifetimes, mut types) = (Vec::new(), Vec::new());
        for &lifetime in bound.ty.lifetimes() {
            lifetimes.push(lifetime_varies(lifetime, outer));
        }
        for child in bound.ty.children() {
            if !matches!(child.head(), Head::Binding(_)) {
                types.push(type_varies(child, outer));
            }
        }
        let is_exact = !matches!(outer, Some(it) if !it.is_exact || has_a_part(bound.ty));
        Varying {
            lifetimes,
            types,
            is_exact,
        }
    }

    /// Whether a generic method's own bound may vary too.
    fn is_in_a_methods_bound(&self, of: TraitRef<'_>) -> bool {
        (self.is_exact || self.lifetimes.contains(&true))
            && of.methods().iter().any(|it| it.has_bound_on_arguments(of))
    }

    fn has_any(&self) -> bool {
        self.types.contains(&true) || self.lifetimes.contains(&true)
    }
}

fn lifetime_varies(lifetime: Lifetime, outer: Option<&Varying>) -> bool {
    match (lifetime, outer) {
        (Lifetime::HigherRanked { .. }, None) => true,
        (Lifetime::Declared(index), Some(it)) => {
            it.lifetimes.get(index as usize).copied().unwrap_or(true)
        }
        _ => false,
    }
}

/// A trait's last parameter is its own witness, whose parts vary.
fn type_varies(ty: TypeRef<'_>, outer: Option<&Varying>) -> bool {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if let (Head::Parameter(index), Some(it)) = (part.head(), outer)
            && it.types.get(index as usize).copied().unwrap_or(true)
        {
            return true;
        }
        for &lifetime in part.lifetimes() {
            if lifetime_varies(lifetime, outer) {
                return true;
            }
        }
    }
    false
}

fn has_a_part(ty: TypeRef<'_>) -> bool {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if matches!(part.head(), Head::Part(_)) {
            return true;
        }
    }
    false
}

fn add_fixed_routes(bound: TypeRef<'_>, outer: &[u32], fixed: &mut Vec<Vec<u32>>) {
    for child in bound.children() {
        let (mut route, mut value) = (outer.to_vec(), child);
        while let (Head::Binding(index), Some(inner)) = (value.head(), value.children().next()) {
            route.push(index);
            value = inner;
        }
        if route.len() > outer.len() {
            fixed.push(route);
        }
    }
}
