// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 255

#![dialect(Rust)]

#[derive(Clone, Copy)]
#[repr(u32)]
enum Wide { A = 7, B = 9, C }

#[derive(Clone, Copy)]
#[repr(i8)]
enum Sign { Less = -1, Equal, Greater }

enum Nested { First, Inner(Option<Option<bool>>), Second, Third }

fn rank(it: Nested) -> u8 {
    match it {
        Nested::First => 1,
        Nested::Inner(None) => 2,
        Nested::Inner(Some(None)) => 3,
        Nested::Inner(Some(Some(_))) => 4,
        Nested::Second => 5,
        Nested::Third => 6,
    }
}

fn main() -> u8 {
    let (wide, sign) = (Wide::B, Sign::Less);
    let inner = [None, Some(None), Some(Some(true))];
    let answers = [
        core::mem::size_of::<Wide>() == 4,
        unsafe { *(&raw const wide as *const u32) } == 9,
        unsafe { *(&raw const sign as *const i8) } == -1,
        matches!(wide, Wide::B) && matches!(Wide::A, Wide::A) && matches!(Wide::C, Wide::C),
        matches!(sign, Sign::Less) && matches!(Sign::Greater, Sign::Greater),
        rank(Nested::First) == 1 && rank(Nested::Second) == 5 && rank(Nested::Third) == 6,
        rank(Nested::Inner(inner[0])) == 2 && rank(Nested::Inner(inner[1])) == 3,
        rank(Nested::Inner(inner[2])) == 4,
    ];
    answers.iter().fold(0, |bits, it| 2 * bits + *it as u8)
}
