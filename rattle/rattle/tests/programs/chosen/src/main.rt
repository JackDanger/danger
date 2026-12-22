// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that picks its allocator. A destructor allocates from it, and a block changes threads.

#![total]

use access::thread_local;
use bump::PerThread;
use std::alloc::Global;
use std::thread;

#[global_allocator]
static HEAP: PerThread = PerThread;

struct Last(Box<u8>);

impl Drop for Last {
    fn drop(&mut self) {
        drop(Box::new(*self.0));
    }
}

thread_local! {
    #[uses(Global)]
    static LAST: Option<Last> = None;
}

fn boxed(value: u8) -> Box<u8>
    ensures { result ≡ value }
{
    LAST.replace(Some(Last(Box::new(value))));
    Box::new(value)
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let (there, here) = thread::join(
        || ensures { result ≡ 24 } { boxed(24) },
        || ensures { result ≡ 18 } { boxed(18) },
    );
    *there + *here
}
