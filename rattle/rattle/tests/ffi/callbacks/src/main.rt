// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A callback has its thread's locals and a whole stack, wherever C calls it from.

use std::thread;

type Callback = extern "C" fn(u64) -> u64;

unsafe extern "C" {
    safe fn call_here(callback: Callback, argument: u64) -> u64;

    safe fn call_twice_on_new_thread(callback: Callback) -> u64;

    safe fn call_as_this_thread_ends(callback: Callback);

    safe fn call_on_two_coroutines(callback: Callback) -> u64;

    safe fn suspend(coroutine: u64);

    safe fn add_to_dropped(amount: u64) -> u64;
}

struct Total(u64);

impl Drop for Total {
    fn drop(&mut self) {
        call_here(report, self.0);
    }
}

access::thread_local! {
    #[uses(std::alloc::Global)]
    static TOTAL: Option<Box<Total>> = None;
}

extern "C" fn report(amount: u64) -> u64 {
    add_to_dropped(amount)
}

/// Adds to this thread's total, and returns that.
extern "C" fn add(amount: u64) -> u64 {
    let mut total = match TOTAL.replace(None) {
        Some(total) => total,
        None => Box::new(Total(0)),
    };
    total.0 += amount;

    let sum = total.0;
    TOTAL.replace(Some(total));
    sum
}

extern "C" fn descend_through_c(depth: u64) -> u64 {
    if depth == 0 { 0 } else { call_here(descend_through_c, depth - 1) + 1 }
}

/// This takes far more stack than C's threads and coroutines have.
extern "C" fn descend_far(_: u64) -> u64 {
    descend_through_c(5000)
}

extern "C" fn take_turns(coroutine: u64) -> u64 {
    let before = descend_far(0);
    suspend(coroutine);
    before + descend_far(0) + coroutine
}

extern "C" fn add_now_and_at_end(amount: u64) -> u64 {
    call_as_this_thread_ends(add);
    add(amount)
}

extern "C" fn check_stacks(_: u64) -> u64 {
    (descend_far(0) == 5000 && call_on_two_coroutines(take_turns) == 20_001 && descend_far(0) == 5000) as u64
}

fn main() -> u8 {
    if add(5) != 5 || call_here(add, 2) != 7 || call_on_two_coroutines(take_turns) != 20_001 || add(0) != 7 {
        return 1;
    }

    if thread::spawn(|| add(1) + call_here(add, 9)).join() != 11 || add_to_dropped(0) != 10 {
        return 2;
    }

    if call_twice_on_new_thread(add) != 3 || add_to_dropped(0) != 13 {
        return 3;
    }

    // C's destructors run after ours, so their calls get new thread locals, which are dropped too.
    if call_twice_on_new_thread(add_now_and_at_end) != 3 || add_to_dropped(0) != 18 {
        return 4;
    }

    if check_stacks(0) + thread::spawn(|| check_stacks(0)).join() + call_twice_on_new_thread(check_stacks) != 3 {
        return 5;
    }

    // By default Linux allows 65,530 mappings, and a borrowed stack takes two.
    for _ in 0..40_000 {
        if call_twice_on_new_thread(add) != 3 {
            return 6;
        }
    }
    if add_to_dropped(0) == 120_018 && add(0) == 7 { 0 } else { 7 }
}
