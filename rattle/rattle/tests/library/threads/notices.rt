// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `notify_one` leaves the other workers asleep, and no job is left waiting.
#![dialect(Rust)]

use std::sync::{Condvar, Mutex};
use std::thread;
use std::time::Duration;

const WORKERS: u32 = 16;
const JOBS: u32 = 20;

struct Pool {
    has_job: bool,
    is_closed: bool,
    idle: u32,
    wakes: u32,
}

fn main() {
    let pool = Mutex::new(Pool { has_job: false, is_closed: false, idle: 0, wakes: 0 });
    let (offered, rested) = (Condvar::new(), Condvar::new());
    thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                let mut state = pool.lock().unwrap();
                while !state.is_closed {
                    state.has_job = false;
                    state.idle += 1;
                    rested.notify_one();
                    state = offered.wait(state).unwrap();
                    state.idle -= 1;
                    state.wakes += 1;
                }
            });
        }

        for _ in 0..JOBS {
            let mut state = pool.lock().unwrap();
            while state.has_job || state.idle < WORKERS {
                state = rested.wait(state).unwrap();
            }
            state.has_job = true;
            drop(state);
            offered.notify_one();

            // Whoever woke has time to count it.
            thread::sleep(Duration::from_millis(5));
        }

        // A wait may end early, so this leaves room for more than one each.
        let mut state = pool.lock().unwrap();
        assert!(state.wakes <= 4 * JOBS);
        state.is_closed = true;
        offered.notify_all();
    });
}
