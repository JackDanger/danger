// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call that is suspended as its thread ends keeps its thread locals until it returns.

use std::thread;

type Callback = extern "C" fn() -> u64;

unsafe extern "C" {
    safe fn start_here(callback: Callback);

    safe fn start_on_new_thread(callback: Callback);

    safe fn suspend();

    safe fn wait_for_result() -> u64;

    safe fn add_to_dropped(amount: u64) -> u64;
}

struct Reported(u64);

impl Drop for Reported {
    fn drop(&mut self) {
        add_to_dropped(self.0);
    }
}

access::thread_local! {
    static PLAIN: u64 = 0;

    static REPORTED: Option<Reported> = None;
}

extern "C" fn keep_plain() -> u64 {
    PLAIN.replace(7);
    suspend();
    PLAIN.replace(0)
}

/// Returns what was dropped while it was suspended.
extern "C" fn keep_reported() -> u64 {
    REPORTED.replace(Some(Reported(5)));
    suspend();
    add_to_dropped(0)
}

fn main() -> u8 {
    thread::spawn(|| start_here(keep_plain)).join();
    if wait_for_result() != 7 {
        return 1;
    }

    start_on_new_thread(keep_plain);
    if wait_for_result() != 7 {
        return 2;
    }

    // On a thread that C started, the drops wait for the call.
    start_on_new_thread(keep_reported);
    if wait_for_result() == 0 && add_to_dropped(0) == 5 {
        0
    } else {
        3
    }
}
