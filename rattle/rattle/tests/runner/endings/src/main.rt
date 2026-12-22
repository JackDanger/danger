// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each way for a test to end. `report.txt` has the expected report.

macro_rules! allocator {
    () => {
        #[global_allocator]
        static HEAP: std::alloc::Heap = std::alloc::Heap;
    };
}

allocator!();

fn main() -> u8 {
    status()
}

fn status() -> u8 {
    7
}

#[cfg(test)]
mod tests {
    use std::{io, thread};

    fn descend(depth: u64) -> u64 {
        descend(depth.wrapping_add(1)).wrapping_add(1)
    }

    #[test]
    fn returns() {
        if super::status() != 7 {
            abort();
        }
    }

    #[test]
    fn aborts() {
        abort();
    }

    #[test]
    fn aborts_on_another_thread() {
        thread::join(|| -> u8 { abort() }, || 0u8);
    }

    #[test]
    fn overflows_the_stack() {
        descend(0);
    }

    #[test]
    fn never_ends() {
        loop {}
    }

    #[test]
    #[unconfined]
    fn has_no_input() {
        let mut buffer = [0u8; 8];
        let Ok(0) = io::read(0, &mut buffer) else {
            abort();
        };
    }
}
