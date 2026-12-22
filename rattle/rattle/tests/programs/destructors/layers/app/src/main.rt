// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reaches a thread local of a crate that it doesn't depend on: by a drop, a supertrait and a future.

#![total]

use mid::Ticket;

access::thread_local! {
    #[uses(Ticket)]
    static HELD: Ticket = mid::ticket();
}

fn drops() {
    let _ticket = mid::ticket();
}

fn counts() -> u8 {
    mid::number_of(&mid::ticket())
}

async fn awaits() -> u8 {
    mid::eventually().await
}

fn main() -> u8 {
    std::thread::join(
        || {
            HELD.replace(Ticket(2));
            drops();
            counts()
        },
        || counts(),
    );
    std::mem::forget(awaits());
    0
}
