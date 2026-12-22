// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use limits::{Bounded, Wrapper, count, highest, name};

#[derive(Clone, Copy)]
struct Point {
    x: u8,
    labels: Option<&'static [&'static str]>,
}

impl Bounded for Point {
    const MAX: Point = Point {
        x: 4,
        labels: Some(&["x", "y"]),
    };
    const NAME: &'static str = "point";

    ghost is_bytes = { refl };
}

fn bits<T: Bounded>() -> u32
    ensures { result ≡ T-Bounded.BITS }
{
    T::BITS
}

fn is_byte<T: Bounded>() -> bool {
    Wrapper::<T>::BITS == 8 && Wrapper::<T>::NAME.len() == Wrapper::<u8>::NAME.len()
}

fn main() -> u8 {
    let (byte, word, width) = (u8::top(), highest::<isize>(), bits::<Point>());
    prove! { (byte ≡ 255) × (width ≡ 8) };

    let (point, same) = (highest::<Point>(), Point::MAX);
    prove! { (point.x ≡ 4) × (same.x ≡ 4) };

    let length = count::<Wrapper<Wrapper<[u8; 7]>>>();
    prove! { length ≡ 7 };

    if word < 0 && name::<Point>().len() == 5 && name::<u8>().len() == 2 && is_byte::<u8>() {
        2 * length as u8
    } else {
        0
    }
}
