// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::collections::HashSet;
use std::mem::{align_of, size_of};
use std::ptr::{addr_of, addr_of_mut};

#[repr(packed)]
#[derive(Clone, Copy)]
struct Header {
    kind: u8,
    length: u32,
    flags: u16,
}

#[repr(C, packed(2))]
#[derive(Clone, Copy)]
struct Two {
    small: u8,
    large: u64,
}

#[repr(packed)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Tagged {
    tag: u8,
    value: u32,
}

#[repr(C)]
struct Outer {
    first: u8,
    header: Header,
    last: u8,
}

fn total(headers: &[Header]) -> u64 {
    let mut sum = 0u64;
    for header in headers {
        sum += header.length as u64 + header.flags as u64 + header.kind as u64;
    }
    sum
}

fn main() {
    println!("{} {}", size_of::<Header>(), align_of::<Header>());
    println!("{} {}", size_of::<Two>(), align_of::<Two>());
    println!("{} {}", size_of::<Outer>(), align_of::<Outer>());
    println!("{}", size_of::<Option<Header>>());
    let mut header = Header { kind: 1, length: 0x0102_0304, flags: 0xabcd };
    header.length += 1;
    let length = header.length;
    let flags = header.flags;
    println!("{} {:#x} {:#x}", header.kind, length, flags);
    let raw = unsafe { addr_of!(header.length).read_unaligned() };
    println!("{:#x}", raw);
    unsafe { addr_of_mut!(header.flags).write_unaligned(7) };
    let flags = header.flags;
    println!("{}", flags);
    let outer = Outer { first: 9, header, last: 8 };
    let inner = outer.header.length;
    println!("{} {} {}", outer.first, inner, outer.last);
    let two = Two { small: 3, large: u64::MAX - 1 };
    let large = two.large;
    println!("{} {}", two.small, large);
    let list = [header, Header { kind: 2, length: 10, flags: 20 }];
    println!("{}", total(&list));
    let first = Tagged { tag: 1, value: 300 };
    let second = Tagged { tag: 1, value: 301 };
    println!("{:?}", first);
    println!("{} {} {:?}", first == second, first < second, first.cmp(&second));
    let set: HashSet<Tagged> = [first.clone(), second, Tagged { tag: 1, value: 300 }].into_iter().collect();
    println!("{}", set.len());
}
