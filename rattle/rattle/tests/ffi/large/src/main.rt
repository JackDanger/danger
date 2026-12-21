// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! C's statics take over 2 GiB, and so do this program's own.

use std::thread;

#[derive(Drop)]
enum Constant {
    Small(u8),
    Large([u8; 2_200_000_000]),
}

static FORTY: Constant = Constant::Small(40);

unsafe extern "C" {
    safe fn last_byte() -> *mut u8;
}

fn main() -> u8 {
    let Constant::Small(forty) = &FORTY else {
        return 1;
    };
    thread::spawn(|| unsafe { *last_byte() = 2 }).join();
    unsafe { *last_byte() + *forty }
}
