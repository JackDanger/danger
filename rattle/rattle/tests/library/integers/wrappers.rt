// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::BTreeSet;
use std::num::{NonZero, NonZeroU8, NonZeroUsize, Saturating, Wrapping};

fn checksum(text: &str) -> u32 {
    let mut sum = Wrapping(0xffff_fff0);
    for byte in text.bytes() {
        sum ^= Wrapping(u32::from(byte));
        sum *= 1_000_003;
        sum += sum >> 39;
    }
    sum.0
}

fn main() {
    println!("{:#x}", checksum("wrapping"));

    let bytes = [Wrapping(200u8), Wrapping(100)];
    println!("{} {:?}", bytes.iter().sum::<Wrapping<u8>>(), bytes.into_iter().product::<Wrapping<u8>>());
    println!("{:>4} {:08b} {}", -bytes[0], !bytes[1], Wrapping(i8::MIN) / Wrapping(-1));

    let mut level = Saturating(250u8);
    level += 10;
    println!("{level} {} {}", level - Saturating(255) - Saturating(1), Saturating(-100i8) * Saturating(2));

    let size = NonZeroUsize::new(8).unwrap();
    println!("{size} {} {} {} {}", 20 / size, 20 % size, size.ilog2(), usize::from(size));
    println!("{:?} {:?} {}", NonZero::new(0i32), NonZeroU8::MAX.checked_add(1), NonZeroU8::try_from(0u8).is_err());
    println!("{:?} {}", "7".parse::<NonZeroU8>(), "0".parse::<NonZeroU8>().unwrap_err());

    let ids: BTreeSet<NonZeroU8> = [3, 0, 1].into_iter().filter_map(|id| NonZero::new(id)).collect();
    println!("{ids:?}");
}
