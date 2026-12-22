// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that a closure's parameters imply on the lifetimes that each call picks.
//!
//! With `Fn(&mut Reader<'a, 'b>)`, a call shows `'b: 'a` and the closure assumes it. A `dyn`'s name has these
//! bounds, so `&'a T` has to give the same ones at each `T`. That leaves out the `'b: 'a` of a `&'a &'b u8`,
//! unless a call picks `'b` too.

use super::{has_well_formed_parts, is_reference};
use crate::{Head, HeadRef, Lifetime, Origin, Outlives};

/// How a later pass reads its own types, which are at some generic arguments.
pub trait Reading<'a> {
    type Type;

    /// It is `None` for a variable.
    fn head(&self, ty: &Self::Type) -> Option<HeadRef<'a>>;

    fn arguments<'t>(&self, ty: &'t Self::Type) -> Vec<&'t Self::Type>;

    /// For each of its lifetimes, the index if a call picks it.
    fn picked(&self, ty: &Self::Type) -> Vec<Option<u32>>;
}

/// The lifetime at this position of a type outlives one that a call picks.
#[derive(Drop)]
pub struct Related<'t, T> {
    pub picked: u32,
    pub ty: &'t T,
    pub position: usize,
}

/// The bounds that a closure's or a function pointer's parameters imply.
pub fn related_by_call<'a, 't, R: Reading<'a>>(
    reading: &R,
    parameters: Vec<&'t R::Type>,
    output: &'t R::Type,
) -> Vec<Related<'t, R::Type>> {
    let mut signature = parameters.clone();
    signature.push(output);
    let (mentioned, mut pending) = (picked_in(reading, signature), Vec::new());
    for parameter in parameters {
        if is_lone_reference(reading, parameter, &mentioned) {
            for target in reading.arguments(parameter) {
                pending.push((target, Vec::new()));
            }
        } else {
            pending.push((parameter, Vec::new()));
        }
    }

    let (mut found, mut seen) = (Vec::new(), Vec::new());
    while let Some((ty, outlived)) = pending.pop() {
        let Some(head) = reading.head(ty).filter(|it| implies_bounds(*it)) else {
            continue;
        };

        let own = reading.picked(ty);
        for (position, longer) in own.iter().enumerate() {
            let around = if longer.is_some() {
                outlived.as_slice()
            } else {
                &[]
            };
            for picked in with_picked(around, &own, &outlived_by_lifetime(head, position)) {
                let is_known = longer.is_some() && seen.contains(&(picked, *longer));
                if !is_known && *longer != Some(picked) {
                    seen.push((picked, *longer));
                    found.push(Related {
                        picked,
                        ty,
                        position,
                    });
                }
            }
        }
        for (position, argument) in reading.arguments(ty).into_iter().enumerate() {
            let shorter = outlived_by_argument(head, position);
            pending.push((argument, with_picked(&outlived, &own, &shorter)));
        }
    }
    found
}

fn implies_bounds(head: HeadRef<'_>) -> bool {
    match head {
        HeadRef::Named(data) => matches!(data.get().origin(), Origin::Written),
        _ => has_well_formed_parts(head.get()),
    }
}

/// Each time that these types have a lifetime that a call picks, outside a function's type or a `dyn`'s bounds.
fn picked_in<'a, R: Reading<'a>>(reading: &R, mut pending: Vec<&R::Type>) -> Vec<Option<u32>> {
    let mut all = Vec::new();
    while let Some(ty) = pending.pop() {
        if let Some(head) = reading.head(ty) {
            all.append(&mut reading.picked(ty));
            if has_well_formed_parts(head.get()) {
                pending.append(&mut reading.arguments(ty));
            }
        }
    }
    all
}

/// A body can shorten a parameter's reference if nothing else has its lifetime, so that one implies nothing.
fn is_lone_reference<'a, R: Reading<'a>>(
    reading: &R,
    parameter: &R::Type,
    mentioned: &[Option<u32>],
) -> bool {
    let own = reading.picked(parameter);
    let mut count = 0usize;
    for it in mentioned {
        if own.contains(it) {
            count = count.saturating_add(1);
        }
    }
    count == 1 && reading.head(parameter).is_some_and(|it| is_reference(it))
}

/// Adds those of a type's own lifetimes that are at these positions.
fn with_picked(outlived: &[u32], own: &[Option<u32>], positions: &[u32]) -> Vec<u32> {
    let mut all = outlived.to_vec();
    for &position in positions {
        if let Some(Some(picked)) = own.get(position as usize) {
            all.push(*picked);
        }
    }
    all
}

/// The positions of the lifetimes that the one at this position has to outlive.
fn outlived_by_lifetime(head: HeadRef<'_>, position: usize) -> Vec<u32> {
    let mut all = Vec::new();
    if let HeadRef::Named(data) = head {
        for bound in data.item().generics().outlives() {
            if let Outlives::Lifetime {
                longer: Lifetime::Declared(longer),
                shorter: Lifetime::Declared(shorter),
            } = *bound
                && longer as usize == position
            {
                all.push(shorter);
            }
        }
    }
    all
}

/// The same for an argument.
fn outlived_by_argument(head: HeadRef<'_>, position: usize) -> Vec<u32> {
    let mut all = Vec::new();
    match head {
        HeadRef::Plain(Head::Reference(_)) => all.push(0),
        HeadRef::Named(data) => {
            for (ty, lifetime) in data.item().outliving_types() {
                if let (Head::Parameter(index), Lifetime::Declared(shorter)) = (ty.head(), lifetime)
                    && index as usize == position
                {
                    all.push(shorter);
                }
            }
        }
        _ => {}
    }
    all
}
