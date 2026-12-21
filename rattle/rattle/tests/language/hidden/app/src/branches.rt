// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable's hidden type outlasts the branch or loop that has the call.

use std::cell::Cell;

trait Parent: Drop {
    fn child(&self) -> Self;

    fn age(&self) -> u32;
}

/// It counts how many are alive.
struct Counted<'a, const N: usize> {
    age: Box<u32>,
    alive: &'a Cell<i32>,
    padding: [u64; N],
}

fn counted<const N: usize>(age: u32, alive: &Cell<i32>) -> Counted<'_, N> {
    alive.set(alive.get() + 1);
    Counted { age: Box::new(age), alive, padding: [0; N] }
}

impl<const N: usize> Drop for Counted<'_, N> {
    fn drop(&mut self) {
        self.alive.set(self.alive.get() - 1);
    }
}

impl<const N: usize> Parent for Counted<'_, N> {
    fn child(&self) -> Self {
        counted(*self.age + 1, self.alive)
    }

    fn age(&self) -> u32 {
        *self.age
    }
}

fn either_arm(parent: &dyn Parent, flag: bool) -> u32 {
    let child = if flag { parent.child() } else { parent.child().child() };
    child.age()
}

fn one_arm(parent: &dyn Parent, flag: bool) -> u32 {
    let child = if flag { Some(parent.child()) } else { None };
    child.map_or(0, |it| it.age())
}

fn never_read(parent: &dyn Parent, flag: bool) -> u32 {
    let _child;
    if flag {
        _child = parent.child();
    }
    0
}

fn from_a_loop(parent: &dyn Parent, flag: bool) -> u32 {
    let mut children = Vec::new();
    for _ in 0..3 {
        if flag {
            children.push(parent.child());
        }
    }
    children.len() as u32
}

fn by_break(parent: &dyn Parent, flag: bool) -> u32 {
    let child = loop {
        if flag {
            break parent.child();
        }
        return 0;
    };
    child.age()
}

fn in_finally(parent: &dyn Parent, flag: bool) -> u32 {
    let child;
    do {
        if flag {
            return 0;
        }
    } finally {
        child = parent.child();
    }
    child.age()
}

fn assigned_late<'a>(first: &'a dyn Parent, second: &'a dyn Parent, flag: bool) -> u32 {
    let parent;
    if flag {
        parent = first;
    } else {
        parent = second;
    }
    let child = match flag {
        true => parent.child(),
        false => parent.child().child(),
    };
    child.age()
}

fn two_at_once(first: &dyn Parent, second: &dyn Parent, flag: bool) -> u32 {
    let (left, right);
    if flag {
        right = second.child();
        left = first.child();
    } else {
        left = first.child().child();
        right = second.child();
    }
    left.age() + right.age()
}

/// The box may go first, and the other arm may move it.
fn past_its_box(parent: Box<dyn Parent + '_>, flag: bool) -> u32 {
    let child = if flag {
        parent.child()
    } else {
        drop(parent);
        return 0;
    };
    drop(parent);
    child.age()
}

fn of_a_child(parent: &dyn Parent, flag: bool) -> u32 {
    let child = if flag { parent.child() } else { parent.child().child() };
    let again: &dyn Parent = &child;
    let grandchild = if flag { again.child() } else { again.child().child() };
    grandchild.age()
}

/// Each pass opens another `dyn`, and gives its stack back.
fn each_pass(parents: [&dyn Parent; 2], flag: bool) -> u32 {
    let mut sum = 0;
    for pass in 0..12_000 {
        let parent = parents[pass % 2];
        let child = if flag { parent.child() } else { parent.child().child() };
        sum += child.age();
    }
    sum
}

pub fn check() {
    let alive = Cell::new(0);
    let (small, large) = (counted::<0>(10, &alive), counted::<200>(20, &alive));
    assert!(either_arm(&small, true) == 11 && either_arm(&large, false) == 22);
    assert!(one_arm(&large, true) == 21 && one_arm(&large, false) == 0);
    assert!(never_read(&large, true) == 0 && never_read(&large, false) == 0);
    assert!(from_a_loop(&large, true) == 3 && from_a_loop(&large, false) == 0);
    assert!(by_break(&large, true) == 21 && by_break(&large, false) == 0);
    assert!(in_finally(&large, true) == 0 && in_finally(&large, false) == 21);
    assert!(assigned_late(&small, &large, true) == 11 && assigned_late(&small, &large, false) == 22);
    assert!(two_at_once(&small, &large, true) == 32 && two_at_once(&small, &large, false) == 33);
    assert!(past_its_box(Box::new(counted::<9>(30, &alive)), true) == 31);
    assert!(past_its_box(Box::new(counted::<9>(30, &alive)), false) == 0);
    assert!(of_a_child(&large, true) == 22 && of_a_child(&large, false) == 24);
    assert!(each_pass([&small, &large], true) == 192_000);
    assert!(alive.get() == 2);
}
