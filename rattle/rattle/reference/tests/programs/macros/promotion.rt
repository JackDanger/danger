// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 23

const fn square(n: u8) -> u8 { n * n }

const NINE: u8 = square(3);
const COMPUTED: &[u8] = &[square(2), NINE];
static NESTED: &[&[u8]] = &[&[], &[1, 2]];

fn nothing<T>() -> &'static [T] { &[] }
fn folded() -> &'static (u8, Option<u8>) { &(1 + 2, Some(4)) }
fn leaked() -> &'static u8 { &NINE }
fn clobber() -> u8 { let junk = [200u8; 64]; junk[3] - 200 }

fn main() -> u8 {
    let (a, b, c) = (folded(), leaked(), COMPUTED);
    let mut items = [5u8, 6].iter();
    let first = match items.next() { Some(it) => *it, None => 0 };
    clobber() + a.0 + *b + c[0] + NESTED[1][1] + nothing::<u8>().len() as u8 + first
}
