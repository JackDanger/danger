// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::num::{
    NonZero, NonZeroI8, NonZeroI64, NonZeroU8, NonZeroU16, NonZeroU32, NonZeroU128, NonZeroUsize,
};

fn main() {
    let (small, negative) = (NonZeroU8::new(200).unwrap(), NonZeroI8::new(-3).unwrap());
    println!("{} {} {}", NonZeroU16::from(small), NonZeroUsize::from(small), NonZero::<i16>::from(small));
    let wide: NonZeroI64 = negative.into();
    println!("{} {}", wide, NonZeroU128::from(NonZeroU32::MAX));

    println!("{:?} {}", NonZeroU8::try_from(NonZeroU16::from(small)).ok(), NonZeroI8::try_from(small).is_err());
    println!("{} {:?}", NonZeroU32::try_from(wide).is_err(), NonZeroI8::try_from(wide).ok());
    println!("{} {:?}", NonZeroU8::try_from(NonZeroU32::new(256).unwrap()).is_err(), NonZeroU16::try_from(small).ok());

    let words = [1u32, 2, 3, 4];
    let (first, last) = (&raw const words[0], &raw const words[3]);
    println!("{} {}", std::ptr::addr_eq(first, &raw const words), std::ptr::addr_eq(first, last));
    println!("{} {}", unsafe { last.offset_from_unsigned(first) }, unsafe { last.offset_from_unsigned(last) });
}
