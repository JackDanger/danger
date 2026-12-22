// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order in which slicing and struct update evaluate and drop. It exits with 0.

/// Appends its digit to a log when it is dropped.
struct Noisy(*mut u64, u64);

impl Drop for Noisy {
    fn drop(&mut self) {
        note(self.0, self.1);
    }
}

fn note(log: *mut u64, digit: u64) -> usize {
    unsafe { *log = *log * 10 + digit };
    digit as usize
}

#[derive(Drop)]
struct Pair {
    first: Noisy,
    pub second: Noisy,
}

fn pair(log: *mut u64) -> Pair {
    note(log, 9);
    Pair {
        first: Noisy(log, 1),
        second: Noisy(log, 2),
    }
}

fn update(log: *mut u64, stops: bool) {
    let kept = Pair {
        second: Noisy(log, note(log, 3) as u64),
        ..pair(log)
    };
    let moved = Pair {
        second: Noisy(log, 4),
        ..kept
    };
    Pair {
        first: Noisy(log, 5),
        ..if stops { return } else { moved }
    };
}

fn slice(log: *mut u64, is_shared: bool) {
    let mut digits = [1, 2, 3, 4, 5];
    let middle = &mut digits[note(log, 1)..note(log, 4)][1..];
    middle[0] = 7;

    let extended = &[6, 8, 9][..=1];
    let chosen = if !is_shared { middle } else { extended };
    note(log, chosen[1..][0]);

    let [_, _, changed, ..] = digits;
    note(log, changed);
}

fn logged(run: fn(*mut u64, bool), flag: bool) -> u64 {
    let mut log = 0;
    run(&raw mut log, flag);
    log
}

fn main() -> u8 {
    let is_right = logged(update, false) == 3925413
        && logged(update, true) == 3925143
        && logged(slice, false) == 1447
        && logged(slice, true) == 1487;
    !is_right as u8
}
