// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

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

/// With little address space, the large stack fits only if dropping an ended thread's blocks gave theirs back.
fn main() {
    println!("{}", can_spawn(1 << 20));
    let mut blocks: Vec<Vec<u8>> = Vec::new();
    thread::scope(|scope| {
        let fill = || blocks = (0..1200).map(|_| Vec::with_capacity(200000)).collect();
        let _ = Builder::new().stack_size(1 << 20).spawn_scoped(scope, fill);
    });
    drop(blocks);
    println!("{}", can_spawn(300 << 20));
}
