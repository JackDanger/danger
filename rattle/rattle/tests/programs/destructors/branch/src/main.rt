// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two destructors have code that uses a thread local which may be gone. Each proves that it isn't reached.

#![total]

use access::thread_local;
use std::thread;

fn count_if<level l>(is_wanted: bool)
    logic l
    total_if {
        -- A comment doesn't hide what follows it.
        is_wanted ≡ true → AreAlive [ types.COUNT-SLOT-stage {l} ] this-call
    }
{
    if is_wanted {
        COUNT.replace(1);
    }
}

struct Quiet;

impl Drop for Quiet {
    fn drop(&mut self)
        total_if { AreAlive [] this-call }
    {
        count_if(false);
    }
}

struct Small {
    value: u8,
    ghost is_small: { value < 10 },
}

impl Drop for Small {
    fn drop(&mut self)
        total_if { AreAlive [] this-call }
    {
        if self.value >= 10 {
            COUNT.replace(2);
        }
    }
}

thread_local! {
    static QUIET: Quiet = Quiet;

    static SMALL: Small = Small { value: 0 };

    #[uses(QUIET, SMALL)]
    static COUNT: u8 = 0;
}

fn work() -> u8 {
    QUIET.replace(Quiet);
    SMALL.replace(Small { value: 9 });
    count_if(true);
    COUNT.replace(0)
}

fn main() -> u8 {
    let (there, here) = thread::join(|| work(), || work());
    if there == 1 && here == 1 { 0 } else { 1 }
}
