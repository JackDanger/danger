// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Rc`'s counts are plain too. Each function says whether all went as it should.

use std::cell::Cell;
use std::rc::{Rc, Weak};
use std::thread;

fn twice<T: Clone>(value: &T) -> (T, T) {
    (value.clone(), value.clone())
}

fn shared() -> bool {
    let first = Rc::new(Cell::new(1u8));
    let (second, third) = twice(&first);
    second.set(7);

    let is_shared = Rc::strong_count(&first) == 3 && Rc::ptr_eq(&first, &third) && third.get() == 7;
    let others = (Rc::into_inner(second), Rc::into_inner(third));
    is_shared && others.0.is_none() && others.1.is_none() && Rc::try_unwrap(first).is_ok()
}

fn observed() -> bool {
    let mut owner = Rc::new(5u8);
    let weak = Rc::downgrade(&owner);
    let is_observed = Rc::get_mut(&mut owner).is_none() && weak.upgrade().is_some();

    *Rc::make_mut(&mut owner) = 6;
    is_observed && weak.upgrade().is_none() && *owner == 6
}

/// It holds the last weak pointer to its own block, and drops that while its value is being dropped.
#[derive(Drop)]
struct Knot(Cell<Weak<Knot>>);

fn knotted() -> bool {
    let knot = Rc::new(Knot(Cell::new(Weak::new())));
    knot.0.set(Rc::downgrade(&knot));
    Rc::weak_count(&knot) == 1
}

fn shortened<'a>(pointer: Rc<&'static u8>) -> Rc<&'a u8> {
    pointer
}

pub fn all_hold() -> bool {
    let (there, here) = thread::join(|| shared(), || shared());
    there && here && observed() && knotted() && **shortened(Rc::new(&3)) == 3
}
