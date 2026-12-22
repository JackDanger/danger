// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! There are 2^30 routes from `A30` to `Base`, so a pass that follows each one never ends.

#![dialect(Rust)]

trait Base: Copy + std::ops::Add<Output = Self> {}

trait A0: Base {}
trait B0: Base {}

impl Base for u8 {}
impl A0 for u8 {}
impl B0 for u8 {}

macro_rules! ladder {
    ($a:ident $b:ident) => {};
    ($a:ident $b:ident $c:ident $d:ident $($rest:ident)*) => {
        trait $c: $a + $b {}
        trait $d: $a + $b {}
        impl $c for u8 {}
        impl $d for u8 {}
        ladder!($c $d $($rest)*);
    };
}

ladder!(
    A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 A5 B5 A6 B6 A7 B7
    A8 B8 A9 B9 A10 B10 A11 B11 A12 B12 A13 B13 A14 B14 A15 B15
    A16 B16 A17 B17 A18 B18 A19 B19 A20 B20 A21 B21 A22 B22 A23 B23
    A24 B24 A25 B25 A26 B26 A27 B27 A28 B28 A29 B29 A30 B30
);

trait Space {
    type Scalar: A30;
}

impl Space for () {
    type Scalar = u8;
}

fn double<T: A30 + B30>(it: T) -> T {
    it + it
}

fn double_in<S: Space>(it: S::Scalar) -> S::Scalar {
    it + it
}

fn main() -> u8 {
    double(3u8) + double_in::<()>(4)
}
