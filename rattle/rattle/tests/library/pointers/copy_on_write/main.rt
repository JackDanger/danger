// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::rc::{Rc, Weak};

struct Loud(u8);

impl Clone for Loud {
    fn clone(&self) -> Loud {
        println!("clone {}", self.0);
        Loud(self.0)
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

fn main() {
    for (has_other, has_weak) in [(false, false), (false, true), (true, false), (true, true)] {
        let mut first = Rc::new(Loud(1));
        let other = has_other.then(|| first.clone());
        let weak = if has_weak {
            Rc::downgrade(&first)
        } else {
            Weak::new()
        };
        let place = Rc::as_ptr(&first);

        Rc::make_mut(&mut first).0 = 2;
        println!(
            "{} {} {} {:?} {:?}",
            Rc::strong_count(&first),
            Rc::weak_count(&first),
            place == Rc::as_ptr(&first),
            other.as_ref().map(|it| it.0),
            weak.upgrade().map(|it| it.0),
        );
    }
}
