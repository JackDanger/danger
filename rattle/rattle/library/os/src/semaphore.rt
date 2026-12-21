// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lock of `std`'s leveled `RwLock`. It has many holders, each with a weight, and no thread starves.
//!
//! It has the parts of `lock`, but its word is the holders' total weight. The thread in the seat marks that
//! word, which keeps every other thread out. It then goes in, or first waits for holders to leave.

mod count;

use crate::lock::{RawLock, queue, word};

const TRIES: usize = 100;

/// Each lost race is another thread's entry or exit, so this bound only makes a loop end.
const RACES: usize = 0xffff_ffff;

/// Adds `weight` to a total that is at most `most`. Once it has had to sleep, it waits for the total to fall
/// to `enough`. With a level that is 0, since each holder that it slept on is bound to wake it.
pub unsafe fn acquire(lock: *mut RawLock, weight: u32, most: u32, enough: u32)
    spec rows { specs.semaphore.Acquires }
{
    unsafe {
        let count = &raw mut (*lock).word;
        if count::barge(count, weight, most, TRIES) {
            return;
        }

        // Losing races is no reason to mark the word, which would make a `try_acquire` fail despite the room.
        if count::enter_if_room(count, weight, most, RACES) {
            return;
        }

        let seat = &raw mut (*lock).seat;
        let tail = &raw mut (*lock).tail;
        let mut flags: [u32; 2] = [0, 0];
        let node = &raw mut flags as *mut u32;

        queue::enqueue(tail, node);
        word::demand(seat);
        queue::dequeue(tail, node);
        count::demand(count, weight, most, enough);
        word::give(seat);
    }
}

/// Enters a semaphore that has no level, unless it finds no room or a thread that is waiting.
pub unsafe fn try_acquire(lock: *mut RawLock, weight: u32, most: u32) -> bool
    spec rows { specs.semaphore.Tries }
{
    unsafe { count::enter_if_room(&raw mut (*lock).word, weight, most, RACES) }
}

/// `negated` is 2^32 less the weight that the holder gives up, which may be only part of its own.
pub unsafe fn release(lock: *mut RawLock, negated: u32)
    spec rows { specs.semaphore.Releases }
{
    unsafe { count::leave(&raw mut (*lock).word, negated) }
}
