// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// Each way in which an enum's tags can be numbered, read from a variable and from memory.

use std::cmp::Ordering;
use std::convert::Infallible;

macro_rules! check {
    ($name:ident, $ty:ty, [$($value:expr => $pattern:pat),*]) => {
        fn $name() {
            #[inline(never)]
            fn by_value(value: $ty) -> usize {
                let mut position = 0;
                $(
                    if matches!(value, $pattern) {
                        return position;
                    }
                    position += 1;
                )*
                position
            }

            #[inline(never)]
            fn by_reference(value: &$ty) -> usize {
                let mut position = 0;
                $(
                    if matches!(*value, $pattern) {
                        return position;
                    }
                    position += 1;
                )*
                position
            }

            let referred = [$(by_reference(&$value)),*];
            let passed = [$(by_value($value)),*];
            println!("{} {referred:?} {passed:?}", stringify!($name));
        }
    };
}

enum FromOne {
    A = 1,
    B,
    C,
    D,
}

enum Negative {
    A = -2,
    B,
    C,
    D,
}

#[repr(u8)]
enum Top {
    A = 253,
    B,
    C,
}

#[repr(i16)]
enum Wide {
    A = -1,
    B,
    C,
}

#[repr(u32)]
enum Large {
    A = 0x8000_0000,
    B,
    C,
}

#[repr(i64)]
enum Lowest {
    A = i64::MIN,
    B,
    C,
}

#[repr(i64)]
enum AcrossZero {
    A = -1,
    B,
    C,
}

enum Gaps {
    A = 3,
    B = 4,
    C = 9,
    D = 200,
}

enum Descending {
    A = 2,
    B = 1,
    C = 0,
}

enum HostFirst {
    Host(bool),
    A,
    B,
}

enum HostBetween {
    A,
    Host(char),
    B,
    C,
}

enum HostLast {
    A,
    B,
    Host(FromOne),
}

enum AbsentFirst {
    _Absent(Infallible),
    Host(bool),
    A,
    B,
}

enum AbsentBetween {
    A,
    _Absent(Infallible),
    B,
    Host(bool),
}

enum AbsentInFront {
    _Absent(Infallible),
    A(u8),
    _Other(Infallible),
    B(u8),
}

check!(from_one, FromOne, [
    FromOne::A => FromOne::A, FromOne::B => FromOne::B, FromOne::C => FromOne::C, FromOne::D => FromOne::D
]);
check!(negative, Negative, [
    Negative::A => Negative::A, Negative::B => Negative::B, Negative::C => Negative::C,
    Negative::D => Negative::D
]);
check!(top, Top, [Top::A => Top::A, Top::B => Top::B, Top::C => Top::C]);
check!(wide, Wide, [Wide::A => Wide::A, Wide::B => Wide::B, Wide::C => Wide::C]);
check!(large, Large, [Large::A => Large::A, Large::B => Large::B, Large::C => Large::C]);
check!(lowest, Lowest, [Lowest::A => Lowest::A, Lowest::B => Lowest::B, Lowest::C => Lowest::C]);
check!(across_zero, AcrossZero, [
    AcrossZero::A => AcrossZero::A, AcrossZero::B => AcrossZero::B, AcrossZero::C => AcrossZero::C
]);
check!(gaps, Gaps, [Gaps::A => Gaps::A, Gaps::B => Gaps::B, Gaps::C => Gaps::C, Gaps::D => Gaps::D]);
check!(descending, Descending, [
    Descending::A => Descending::A, Descending::B => Descending::B, Descending::C => Descending::C
]);
check!(ordering, Ordering, [
    Ordering::Less => Ordering::Less, Ordering::Equal => Ordering::Equal,
    Ordering::Greater => Ordering::Greater
]);
check!(host_first, HostFirst, [
    HostFirst::Host(false) => HostFirst::Host(false), HostFirst::Host(true) => HostFirst::Host(true),
    HostFirst::A => HostFirst::A, HostFirst::B => HostFirst::B
]);
check!(host_between, HostBetween, [
    HostBetween::A => HostBetween::A, HostBetween::Host('\0') => HostBetween::Host('\0'),
    HostBetween::Host(char::MAX) => HostBetween::Host(_), HostBetween::B => HostBetween::B,
    HostBetween::C => HostBetween::C
]);
check!(host_last, HostLast, [
    HostLast::A => HostLast::A, HostLast::B => HostLast::B,
    HostLast::Host(FromOne::A) => HostLast::Host(FromOne::A),
    HostLast::Host(FromOne::D) => HostLast::Host(_)
]);
check!(absent_first, AbsentFirst, [
    AbsentFirst::Host(true) => AbsentFirst::Host(_), AbsentFirst::A => AbsentFirst::A,
    AbsentFirst::B => AbsentFirst::B
]);
check!(absent_between, AbsentBetween, [
    AbsentBetween::A => AbsentBetween::A, AbsentBetween::B => AbsentBetween::B,
    AbsentBetween::Host(false) => AbsentBetween::Host(false),
    AbsentBetween::Host(true) => AbsentBetween::Host(true)
]);
check!(absent_in_front, AbsentInFront, [
    AbsentInFront::A(1) => AbsentInFront::A(_), AbsentInFront::B(1) => AbsentInFront::B(_)
]);
check!(optional, Option<&'static u8>, [None => None, Some(&7) => Some(_)]);
check!(nested, Option<Option<bool>>, [
    None => None, Some(None) => Some(None), Some(Some(false)) => Some(Some(false)),
    Some(Some(true)) => Some(Some(true))
]);

fn main() {
    from_one();
    negative();
    top();
    wide();
    large();
    lowest();
    across_zero();
    gaps();
    descending();
    ordering();
    host_first();
    host_between();
    host_last();
    absent_first();
    absent_between();
    absent_in_front();
    optional();
    nested();
}
