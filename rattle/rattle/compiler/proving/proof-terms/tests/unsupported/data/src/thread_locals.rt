// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thread locals, which the global allocator is ordered among.

// Limit: A thread local whose type names a function pointer or a `dyn Fn`.
// Error: a function pointer
pub mod pointer {
    std::thread_local! {
        pub static HOOK: Option<fn()> = None;
    }
}

// Limit: A thread local whose type names a function pointer or a `dyn Fn`.
// Error: a function pointer
pub mod closure {
    std::thread_local! {
        pub static HOOK: Option<&'static dyn Fn()> = None;
    }
}

// Limit: A global allocator that calls `Global`, or that needs a thread local which does.
// Error: a global allocator that calls `Global`
pub mod allocator {
    #[global_allocator]
    static HEAP: std::alloc::Global = std::alloc::Global;
}

// Limit: A total definition that allocates or uses a thread local, unless its declaration asks for that to be alive.
// Error: may be gone when the declared function is called
pub mod definition {
    #[unsafe(defines(below::ends))]
    fn ends() {
        drop(vec![1u8]);
    }
}

// Limit: A total definition that allocates or uses a thread local, unless its declaration asks for that to be alive.
// Error: may be gone when the declared function is called
pub mod not_below_the_type {
    #[unsafe(defines(below::ordered::Token))]
    type Owned = u8;

    #[unsafe(defines(below::ordered::ends))]
    fn ends() {
        below::beside::ends();
    }
}
