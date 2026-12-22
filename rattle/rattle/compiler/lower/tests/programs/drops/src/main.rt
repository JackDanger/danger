// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The drops that no source declares. It exits with 0, or with the number of the case that failed.

/// Dropping one appends its digit to a log.
struct Loud(*mut u64, u64);

impl Drop for Loud {
    fn drop(&mut self) {
        let Loud(log, digit) = *self;
        unsafe { *log = *log * 10 + digit };
    }
}

fn consume<T: Drop>(_value: T) {}

fn first<A, B: Drop>(pair: (A, B)) -> A {
    pair.0
}

/// Its closure's receiver needs a drop flag.
fn maybe_consume<T: Drop>(first: T, second: T, is_early: bool) {
    let closure = move |is_early: bool| {
        if is_early {
            consume(first);
        }
        consume(second);
    };
    closure(is_early);
}

fn main() -> u8 {
    let mut digits = 0;
    let log = &raw mut digits;

    consume((Loud(log, 1), 7u8, (Loud(log, 2),)));
    if digits != 12 {
        return 1;
    }

    consume([Loud(log, 3), Loud(log, 4)]);
    if digits != 1234 {
        return 2;
    }

    consume(first((Loud(log, 6), Loud(log, 5))));
    if digits != 123456 {
        return 3;
    }

    let mut slots = [Loud(log, 8), Loud(log, 7)];
    let lent: &mut [Loud] = &mut slots;
    lent[1] = Loud(log, 9);
    consume(slots);
    if digits != 123456789 {
        return 4;
    }

    maybe_consume(Loud(log, 1), Loud(log, 2), true);
    maybe_consume(Loud(log, 4), Loud(log, 3), false);
    if digits == 1234567891234 { 0 } else { 5 }
}
