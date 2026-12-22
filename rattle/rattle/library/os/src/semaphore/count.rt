// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word that counts its holders. Any thread may barge in on it, and one at a time may demand it.

use crate::intrinsics;

/// While the demander has set this bit, the count only falls.
const MARK: u32 = 0x8000_0000;

pub unsafe fn barge(word: *mut u32, weight: u32, most: u32, mut tries: usize) -> bool
    spec rows { specs.count_rows.Barges }
{
    while tries != 0 {
        tries -= 1;
        let seen = unsafe { intrinsics::atomic_load(word) };
        if seen <= most {
            if unsafe { intrinsics::compare_exchange(word, seen, seen + weight) } == seen {
                return true;
            }
        }
        intrinsics::spin_loop();
    }
    false
}

/// As `barge`, but it gives up as soon as it finds no room, so `tries` counts only lost races.
pub unsafe fn enter_if_room(word: *mut u32, weight: u32, most: u32, mut tries: usize) -> bool
    spec rows { specs.count_rows.Barges }
{
    while tries != 0 {
        tries -= 1;
        let seen = unsafe { intrinsics::atomic_load(word) };
        if seen > most {
            return false;
        }
        if unsafe { intrinsics::compare_exchange(word, seen, seen + weight) } == seen {
            return true;
        }
        intrinsics::spin_loop();
    }
    false
}

pub unsafe fn demand(word: *mut u32, weight: u32, most: u32, enough: u32)
    spec rows { specs.count_rows.Demands }
{
    unsafe {
        if intrinsics::fetch_add(word, MARK) > most {
            drain(word, MARK + enough);
        }
        // This also clears the mark.
        intrinsics::fetch_add(word, MARK + weight);
    }
}

/// Waits for the word to fall to `goal`. Adding 0 finds the latest count, which a load might not.
unsafe fn drain(word: *mut u32, goal: u32)
    spec rows { specs.count_rows.Drains }
{
    loop {
        let seen = unsafe { intrinsics::fetch_add(word, 0) };
        if seen <= goal {
            return;
        }
        unsafe { intrinsics::wait(word, seen) };
    }
}

pub unsafe fn leave(word: *mut u32, negated: u32)
    spec rows { specs.count_rows.Leaves }
{
    if unsafe { intrinsics::fetch_add(word, negated) } >= MARK {
        intrinsics::wake_all(word);
    }
}
