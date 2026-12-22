// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks that one thread allocates and another frees, also in a destructor while its thread ends.

#![total]

use core::marker::Owns;
use core::operations;
use std::thread;
use std::thread_local::{self, ThreadLocal};

const SIZE: usize = 24;
const ALIGN: usize = 8;

struct Block(*mut u8);

unsafe impl Owns for Block {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.block_definition Self-mir };
}

unsafe impl Send for Block {}

impl Block {
    fn new() -> Block {
        let start = heap::allocate(SIZE, ALIGN);
        unsafe {
            if operations::addr(start) == 0 {
                operations::heap_overflow();
            }
        }
        Block(start)
    }
}

impl Drop for Block {
    fn drop(&mut self) {
        unsafe { heap::deallocate(self.0, SIZE, ALIGN) }
    }
}

struct Late(Block);

impl Drop for Late {
    fn drop(&mut self) {
        let _ = Block::new();
    }
}

#[thread_local(uses(heap::ENDING))]
static LATE: ThreadLocal<Late>;

fn replace_late(late: Option<Late>) -> Option<Late> {
    unsafe {
        thread_local::replace(&raw const LATE, late, thread_local::destroy::<Late>, thread_local::stage(&raw const LATE))
    }
}

fn free(_block: Block) {}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let first = Block::new();
    let late = Late(Block::new());
    let (second, _) = thread::join(
        || {
            // This comes before the thread's first allocation, yet `LATE` is destroyed before the heap ends.
            let _ = replace_late(Some(late));
            let second = Block::new();
            free(first);
            second
        },
        || (),
    );
    free(second);
    42
}
