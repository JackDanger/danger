// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Maps, counted pointers, locks, files and a stream under limits, with no clause or proof. `specs/Allows.antt`
//! has the limits.

/// These make no system call.
mod counting {
    use std::collections::HashMap;
    use std::rc::Rc;
    use std::sync::{Arc, Mutex};

    pub fn look_up(key: u8) -> u8 {
        let shared = Rc::new(40u8);
        let table: HashMap<u8, Rc<u8>> = [1, 2].into_iter().map(|it| (it, shared.clone())).collect();
        table.get(&key).map_or(0, |found| **found)
    }

    pub fn add_under_a_lock(first: u8, second: u8) -> u8 {
        let sum = Arc::new(Mutex::new(*Box::new(first).clone()));
        let mut guard = sum.lock();
        *guard = guard.wrapping_add(second);
        *guard
    }
}

mod reading {
    #[unconfined]
    pub fn length(path: &str) -> Option<usize> {
        std::fs::read(path).ok().map(|bytes| bytes.len())
    }
}

mod warning {
    use std::io::Write;

    #[unconfined]
    pub fn warn() {
        let _ = std::io::stderr().write_all("it exists\n".as_bytes());
    }
}

#[unconfined]
fn main() -> u8 {
    if reading::length("/no/such/file").is_some() {
        warning::warn();
    }
    counting::add_under_a_lock(counting::look_up(2), 2)
}
