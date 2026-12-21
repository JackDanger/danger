// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One recursion of each kind, and a generic driver that only some of its users reenter.

#![dialect(Rust)]

use std::lang::rust::native;

trait Machine {
    fn step(&mut self) -> bool;
}

fn run<M: Machine>(machine: &mut M) {
    while machine.step() {}
}

struct Inner(u32);

impl Machine for Inner {
    fn step(&mut self) -> bool {
        self.0 /= 2;
        self.0 > 0
    }
}

/// It calls another instance of `run`, which isn't recursion.
struct Outer(u32);

impl Machine for Outer {
    fn step(&mut self) -> bool {
        run(&mut Inner(self.0));
        false
    }
}

struct Reentrant(u32);

impl Machine for Reentrant {
    fn step(&mut self) -> bool {
        if self.0 > 0 {
            run(&mut Reentrant(self.0 - 1));
        }
        false
    }
}

/// Its drop recurses too.
#[derive(Clone)]
enum Chain {
    End,
    Link(Box<Chain>),
}

fn tail_call(n: u32) -> u32 {
    if n == 0 { 0 } else { tail_call(n - 1) }
}

fn by_closure(n: u32) -> bool {
    n.checked_sub(1).is_some_and(|less| by_closure(less))
}

struct Callback(fn(&Callback, u32));

fn by_pointer(callback: &Callback, n: u32) {
    if n > 0 {
        (callback.0)(callback, n - 1);
    }
}

trait Visit {
    fn visit(&self, next: &dyn Visit, n: u32);
}

struct ByDyn;

impl Visit for ByDyn {
    fn visit(&self, next: &dyn Visit, n: u32) {
        if n > 0 {
            next.visit(next, n - 1);
        }
    }
}

fn in_a_thread(n: u32) -> u32 {
    if n == 0 { 0 } else { in_a_thread(n - 1) }
}

unsafe extern "C" {
    fn qsort(all: &mut [i32], size: usize, by: extern "C" fn(&i32, &i32) -> i32);
}

extern "C" fn by_c(a: &i32, b: &i32) -> i32 {
    if *a > 0 {
        unsafe { qsort(&mut [*a - 1, *b - 1], 4, by_c) };
    }
    0
}

fn deferred(n: u32) {
    if n > 0 {
        native::thread::scope(|scope| drop(scope.defer(move || deferred(n - 1))));
    }
}

fn main() {
    deferred(3);
    by_c(&3, &3);
    run(&mut Outer(3));
    run(&mut Reentrant(3));
    let _copy = Chain::Link(Box::new(Chain::End)).clone();
    tail_call(3);
    by_closure(3);
    by_pointer(&Callback(by_pointer), 3);
    ByDyn.visit(&ByDyn, 3);
    std::thread::spawn(|| in_a_thread(3)).join();
}
