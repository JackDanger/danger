// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::sync::{Barrier, Mutex};
use std::thread::{self, Builder};

fn can_spawn(stack_size: usize) -> bool {
    match Builder::new().stack_size(stack_size).spawn(|| 7) {
        Ok(handle) => {
            let _ = handle.join();
            true
        }
        Err(_) => false,
    }
}

/// A thread that frees some of an ended thread's blocks, and then waits, mustn't keep the rest from being given back.
fn main() {
    let some: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::with_capacity(600));
    let mut others: Vec<Vec<u8>> = Vec::with_capacity(600);
    let turn = Barrier::new(2);
    thread::scope(|scope| {
        let free = || {
            // It has a heap before there is anything to adopt.
            let own = Box::new(1);
            turn.wait();
            turn.wait();
            some.lock().unwrap().clear();
            turn.wait();
            turn.wait();
            drop(own);
        };
        let _ = Builder::new().stack_size(1 << 20).spawn_scoped(scope, free);
        turn.wait();

        thread::scope(|inner| {
            let fill = || {
                let mut some = some.lock().unwrap();
                for _ in 0..600 {
                    some.push(Vec::with_capacity(200000));
                    others.push(Vec::with_capacity(200000));
                }
            };
            let _ = Builder::new().stack_size(1 << 20).spawn_scoped(inner, fill);
        });
        turn.wait();
        turn.wait();
        others.clear();
        println!("{}", can_spawn(300 << 20));
        turn.wait();
    });
}
