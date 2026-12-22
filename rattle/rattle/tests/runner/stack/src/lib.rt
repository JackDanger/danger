// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library with tests in every place that allows them.
//!
//! `../check.sh` deletes each paragraph that starts with a test's attribute, and compares the builds.

#[cfg(test)]
mod tests;

#[cfg(test)]
use std::thread;

#[cfg(test)]
pub fn check(condition: bool) {
    if !condition {
        abort();
    }
}

#[cfg(test)]
macro_rules! check_eq {
    ($left:expr, $right:expr) => { crate::check($left == $right) };
}

#[cfg(test)]
const FOUR: u8 = 2 * 2;

#[cfg(test)]
impl<T> Weigh for Stack<T> {
    fn weigh(&self) -> u8 {
        self.len
    }
}

#[test]
fn joins_threads() {
    let (left, right) = thread::join(|| twice(|| 1), || twice(|| 2));
    check(left == 2);
    check_eq!(right, FOUR);
}

#[cfg(test)]
pub async fn never_awaited(pair: (u64, bool, u16)) -> u16 {
    pair.2
}

pub trait Weigh {
    fn weigh(&self) -> u8;
}

impl Weigh for u8 {
    fn weigh(&self) -> u8 {
        twice(|| *self)
    }
}

fn twice<F: Fn() -> u8 + Unconditional + Drop>(function: F) -> u8 {
    function().wrapping_add(function())
}

pub async fn ready(value: u8) -> u8 {
    value
}

#[derive(Drop)]
struct Node<T> {
    value: T,
    below: Option<Box<Node<T>>>,
}

#[derive(Drop)]
pub struct Stack<T> {
    top: Option<Box<Node<T>>>,
    len: u8,
}

impl<T> Stack<T> {
    pub fn new() -> Stack<T> {
        Stack { top: None, len: 0 }
    }

    #[cfg(test)]
    pub fn of(value: T) -> Stack<T> {
        Stack::new().push(value)
    }

    pub fn push(self, value: T) -> Stack<T> {
        let Stack { top, len } = self;
        Stack {
            top: Some(Box::new(Node { value, below: top })),
            len: len.saturating_add(1),
        }
    }
}

#[cfg(test)]
impl<T> Stack<T> {
    fn is_empty(&self) -> bool {
        self.len == 0
    }
}
