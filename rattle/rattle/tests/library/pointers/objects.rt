// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::Cell;
use std::fmt::Debug;
use std::rc::{Rc, RcDyn, Weak};
use std::sync::Arc;

trait Listener {
    fn hear(&self, amount: u32) -> u32;
}

struct Total(Cell<u32>);

impl Listener for Total {
    fn hear(&self, amount: u32) -> u32 {
        self.0.set(self.0.get() + amount);
        self.0.get()
    }
}

impl Drop for Total {
    fn drop(&mut self) {
        println!("dropped at {}", self.0.get());
    }
}

/// Its drop lets go of the last weak pointer to its own block.
struct Selfish(Cell<Option<Weak<dyn Listener>>>);

impl Listener for Selfish {
    fn hear(&self, amount: u32) -> u32 {
        amount
    }
}

impl Drop for Selfish {
    fn drop(&mut self) {
        println!("{}", self.0.take().unwrap().upgrade().is_none());
    }
}

fn twice(listener: &dyn Listener) -> u32 {
    listener.hear(1) + listener.hear(1)
}

/// The weak pointer frees the block, by the size and alignment in its table.
fn outlive<'a>(value: Rc<dyn Debug + 'a>) {
    let weak = RcDyn::downgrade(&value).clone();
    println!("{value:?} {} {}", weak.strong_count(), weak.weak_count());
    drop(value);
    println!("{:?}", weak.upgrade());
}

fn main() {
    let text = String::from("borrowed");
    outlive(Rc::new(&text));
    outlive(Rc::new(()));
    outlive(Rc::new([1u8, 2, 3]));
    outlive(Rc::new(u128::MAX));
    println!("{} {}", size_of::<Option<Rc<dyn Debug>>>(), size_of::<Weak<dyn Debug>>());

    let total = Rc::new(Total(Cell::new(0)));
    let object: Rc<dyn Listener> = total.clone();
    let weak: Weak<dyn Listener> = RcDyn::downgrade(&object);
    println!("{} {} {}", object.hear(5), twice(&*object), Rc::strong_count(&total));
    println!("{}", RcDyn::ptr_eq(&object, &object.clone()));

    drop(object);
    println!("{:?}", weak.upgrade().map(|it| it.hear(3)));
    drop(total);
    println!("{}", weak.upgrade().is_none());

    let offset = 4;
    let add: Arc<dyn Fn(u32) -> u32 + Send + Sync> = Arc::new(move |n| n + offset);
    println!("{}", add.clone()(add(1)));

    let selfish = Rc::new(Selfish(Cell::new(None)));
    let itself: Weak<Selfish> = Rc::downgrade(&selfish);
    selfish.0.set(Some(itself));
    drop::<Rc<dyn Listener>>(selfish);
}
