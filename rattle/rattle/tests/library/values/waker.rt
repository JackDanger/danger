// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::sync::Arc;
use std::task::{Context, Task, Wake, Waker};

struct Loud(u8);

impl Wake for Loud {
    fn wake(self: Arc<Self>) {
        println!("woke {}, which has {} owners", self.0, Arc::strong_count(&self));
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

/// A task with no id.
#[derive(Clone, Copy)]
struct Nameless(usize);

impl Task for Nameless {
    fn wake_by_ref(&self) {}

    fn waker(&self) -> Waker {
        Waker::new(*self)
    }
}

struct Idle;

impl Wake for Idle {
    fn wake(self: Arc<Self>) {}
}

/// A task whose id is the address that it holds.
#[derive(Clone, Copy)]
struct At<T: 'static>(&'static T);

impl<T: Sync + 'static> Task for At<T> {
    fn wake_by_ref(&self) {}

    fn waker(&self) -> Waker {
        Waker::new(At(self.0))
    }

    fn id(&self) -> usize {
        std::ptr::from_ref(self.0).addr()
    }
}

/// The block after an `Arc` of nothing may start at its value's address.
fn neighbors_differ() {
    let idle = Waker::from(Arc::new(Idle));
    let next = Waker::new(At(Box::leak(Box::new([0usize; 2]))));
    assert!(!idle.will_wake(&next));
    assert!(idle.will_wake(&idle.clone()));

    let shared: &'static Arc<Idle> = Box::leak(Box::new(Arc::new(Idle)));
    assert!(!Waker::from(shared.clone()).will_wake(&Waker::new(At(&**shared))));
}

fn main() {
    neighbors_differ();

    let nameless = Waker::new(Nameless(0));
    assert!(nameless.will_wake(&nameless));

    let kept = Waker::from(Arc::new(Loud(0)));
    for number in 1..3 {
        let waker: Waker = Arc::new(Loud(number)).into();
        let other = Context::from_waker(&waker).waker().clone();
        println!("{} {}", other.will_wake(&waker), other.will_wake(&kept));
        waker.wake();
        other.wake_by_ref();
        println!("one waker is left");
    }
    kept.wake();
    Waker::noop().clone().wake();
}
