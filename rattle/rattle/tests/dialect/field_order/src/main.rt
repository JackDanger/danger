// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::mem::size_of;

/// It is public, so that the crate's contracts have to declare the same order.
pub struct Simple {
    pub a: u8,
    pub b: u32,
    pub c: u8,
}

#[repr(C)]
struct Fixed {
    a: u8,
    b: u32,
    c: u8,
}

struct Nested {
    a: u16,
    inner: Simple,
    b: [u8; 2],
}

/// The small fields go next to the tag.
enum Tagged {
    A(u32, u8, u16),
    B(u32),
}

/// This one needs no tag, as the `bool` has spare values.
enum InNiche {
    A(u16, u32, u8, bool),
    B(u32),
}

/// A `char` has no spare values, even inside a struct, so these need a tag.
enum HasChar {
    A(char, u8),
    B(u8),
}

enum HasLetter {
    A(Letter, u8),
    B(u8),
}

struct Letter(u32, char);

/// The `String` goes first.
struct InPart {
    a: u8,
    text: String,
    b: u8,
}

static FIRST: Simple = Simple { a: 1, b: 2, c: 3 };

// Another crate's private fields count if their type has a `repr`, or is the library's.
pub struct HasId(pub held::Id, pub u64, pub held::Id, pub u32);

struct HasAddress(std::net::Ipv4Addr, u64, u32);

enum InHeldNiche {
    A(u8, held::Flagged, u8),
    B(u16),
}

const HAS_ID: usize = size_of::<HasId>();

fn swap_ends(it: &mut Simple) {
    let a = it.a;
    it.a = it.c;
    it.c = a;
}

fn main() {
    println!("{} {} {}", size_of::<Simple>(), size_of::<Fixed>(), size_of::<Nested>());
    println!("{} {} {}", size_of::<Tagged>(), size_of::<InNiche>(), size_of::<InPart>());

    let inner = Simple { a: FIRST.a, b: FIRST.b, c: FIRST.c };
    let mut nested = Nested { a: 4, inner, b: [5, 6] };
    swap_ends(&mut nested.inner);
    println!("{} {} {}", nested.inner.a, nested.inner.b, nested.inner.c);

    if let Tagged::A(a, b, c) = Tagged::A(7, nested.b[1], nested.a) {
        println!("{} {} {}", a, b, c);
    }
    if let InNiche::A(a, b, c, d) = InNiche::A(8, 9, 10, true) {
        println!("{} {} {} {}", a, b, c, d);
    }
    println!("{} {} {} {}", size_of::<HasId>(), HAS_ID, size_of::<HasAddress>(), size_of::<InHeldNiche>());
    println!("{} {}", size_of::<HasChar>(), size_of::<HasLetter>());
}
