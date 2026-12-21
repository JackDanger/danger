// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.

fn next(it: &mut u8) -> &mut u8 {
    it
}

fn chained(x: &mut u8) {
    loop {
        *next(next(next(x))) = 1;
    }
}

fn bad_start_used(x: &mut u8) {
    let end = next(next(next(x)));
    *x = 1;
    *end = 2;
}

fn bad_reborrowed_each_turn(x: &mut u8, y: &mut u8) {
    let mut kept = y;
    let start = next(x);
    loop {
        let again = &mut *start;
        *kept = 1;
        kept = again;
    }
}

// Each call of a chain has the witnesses of the earlier calls inside its own.

fn count(all: &Vec<u8>) -> usize {
    all.iter().map(|it| *it).filter(|it| *it > 0).skip(1).count()
}

fn bad_pushed_during(all: &mut Vec<u8>) -> usize {
    let rest = all.iter().map(|it| *it).skip(1).take(2);
    all.push(3);
    rest.count()
}

fn first(all: &mut Vec<u8>) -> &u8 {
    loop {
        if let Some(it) = all.iter().skip(0).take(1).next() {
            return it;
        }
        all.push(1);
    }
}

fn bad_other_lifetime<'a, 'b>(left: &'a Vec<u8>, right: &'b Vec<u8>) -> Option<&'a u8> {
    left.iter().chain(right.iter()).skip(1).take(1).next()
}

fn own_lifetime<'a, 'b>(left: &'a Vec<u8>, right: &'b Vec<u8>) -> Option<&'a u8> {
    left.iter().zip(right.iter()).skip(1).map(|it| it.0).next()
}

// A returned chain has many lifetimes to choose.

fn returned<'a, 'b>(left: &'a [u8], right: &'b [u8]) -> impl Iterator<Item = (&'a u8, &'b u8)> {
    let rest = right.iter().map(|it| it).map(|it| it).map(|it| it);
    left.iter().map(|it| it).map(|it| it).zip(rest).map(|it| it)
}

fn bad_swapped<'a, 'b>(left: &'a [u8], right: &'b [u8]) -> impl Iterator<Item = (&'a u8, &'b u8)> {
    let rest = left.iter().map(|it| it).map(|it| it).map(|it| it);
    right.iter().map(|it| it).map(|it| it).zip(rest).map(|it| it)
}
