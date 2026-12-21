// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

asm fn lacks_code() {}

fn is_not_asm() for "x86-64-v3" { code } {}

asm fn twice() for "x86-64-v3" { code } for "x86-64-v3" { code } {}

asm fn other() for "aarch64" { code } {}

asm fn generic<T>(value: &T) for "x86-64-v3" { code } {}

asm fn bounded<'a, 'b: 'a>(left: &'a u8, right: &'b u8) for "x86-64-v3" { code } {}

async asm fn later() for "x86-64-v3" { code } {}

#[inline]
asm fn inlined() for "x86-64-v3" { code } {}

asm fn with_ghost() ghost n: { ℕ } for "x86-64-v3" { code } {}

asm fn starred() requires* { resource } for "x86-64-v3" { code } {}

asm fn prints() ensures io { claim } for "x86-64-v3" { code } {}

asm fn wide(value: u128) for "x86-64-v3" { code } {}

asm fn raw(pointer: *const u8) for "x86-64-v3" { code } {}

asm fn forever(value: &'static [u8]) for "x86-64-v3" { code } {}

asm fn nested(rows: &[&[u8]]) for "x86-64-v3" { code } {}

asm fn by_value(words: [u64; 2]) for "x86-64-v3" { code } {}

asm fn lends(value: &u8) -> &u8 for "x86-64-v3" { code } { value }

struct Counter;

impl Counter {
    asm fn method() for "x86-64-v3" { code } {}
}

asm fn main() for "x86-64-v3" { code } {}

enum Side {
    Left,
    Right,
}

asm fn chooses(side: &Side) for "x86-64-v3" { code } {}

struct Pair<T>(T, T);

asm fn of_generic(pairs: &[Pair<u8>]) for "x86-64-v3" { code } {}

asm fn of_tuple(pair: &(u8, u8)) for "x86-64-v3" { code } {}

asm fn takes_struct(counter: Counter) for "x86-64-v3" { code } {}
