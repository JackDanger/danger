// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Leaks a box in an arena that lies in another arena. Another thread resets the inner one, and two threads fill it.

#![total]

use arena::Arena;
use std::alloc::Global;
use core::mem::forget;
use std::thread;

fn main() -> u8
    ensures { (result ≡ 42) ⊎ (result ≡ 1) }
{
    let Ok(outer) = Arena::new_in(2, Global) else { return 1 };
    let Ok(mut inner) = Arena::new_in(2, &*outer) else { return 1 };
    let Ok(leaked) = Box::try_new_in(0u8, &*inner) else { return 1 };
    forget(leaked);
    let (inner, _) = thread::join(|| { inner.reset(); inner }, || ());
    let bump = &*inner;
    let (other, boxed) = thread::join(
        || Box::try_new_in(0u8, bump),
        || ensures { (result ≡ Ok 42) ⊎ (result ≡ Err 42) } { Box::try_new_in(42, bump) },
    );
    let (Ok(_), Ok(boxed)) = (other, boxed) else { return 1 };
    *boxed
}
