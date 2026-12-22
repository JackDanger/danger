// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::rc::Rc;
use std::sync::Arc;

trait Counter {
    fn get(&self) -> u32;
    fn set(&mut self, value: u32);
}

// The second field moves the value away from the counts.
struct Loud(u32, u128);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {} {}", self.0, self.1);
    }
}

impl Counter for Loud {
    fn get(&self) -> u32 {
        self.0
    }

    fn set(&mut self, value: u32) {
        self.0 = value;
    }
}

fn main() {
    let mut object: Arc<dyn Counter> = Arc::new(Loud(1, 0));
    Arc::get_mut(&mut object).unwrap().set(2);
    Arc::get_mut(&mut object).unwrap().set(3);
    let other = object.clone();
    let was_shared = Arc::get_mut(&mut object).is_none();
    drop(other);
    let weak = Arc::downgrade(&object);
    println!("{} {} {}", object.get(), was_shared, Arc::get_mut(&mut object).is_none());
    println!("{}", weak.upgrade().is_some());
    drop(weak);
    Arc::get_mut(&mut object).unwrap().set(4);
    drop(object);

    let mut bytes: Rc<dyn std::io::Write> = Rc::new(Vec::new());
    let count = Rc::get_mut(&mut bytes).unwrap().write(b"abc").unwrap();
    let other = bytes.clone();
    println!("{} {}", count, Rc::get_mut(&mut bytes).is_none());
    drop(other);
    let weak = Rc::downgrade(&bytes);
    println!("{}", Rc::get_mut(&mut bytes).is_none());
    drop(weak);
    println!("{}", Rc::get_mut(&mut bytes).is_some());
}
