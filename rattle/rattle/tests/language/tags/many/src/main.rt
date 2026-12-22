// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What goals learn of enums with so many variants that a sum over them has a definition.

use std::process::ExitCode;

#[derive(Clone, Copy)]
enum Plain {
    V0,
    V1,
    V2,
    V3,
    V4,
    V5,
    V6,
    V7,
    V8,
    V9,
    V10,
    V11,
    V12,
    V13,
    V14,
    V15,
    V16,
    V17,
    V18,
    V19,
}

#[derive(Clone, Copy)]
enum Spaced {
    S0 = -6,
    S1 = -3,
    S2 = 0,
    S3 = 3,
    S4 = 6,
    S5 = 9,
    S6 = 12,
    S7 = 15,
    S8 = 18,
    S9 = 21,
    S10 = 24,
    S11 = 27,
    S12 = 30,
    S13 = 33,
    S14 = 36,
    S15 = 39,
    S16 = 42,
    S17 = 45,
    S18 = 48,
    S19 = 51,
}

#[derive(Drop)]
enum Holding<T> {
    W0(T, u8),
    W1(T, u8),
    W2(T, u8),
    W3(T, u8),
    W4(T, u8),
    W5(T, u8),
    W6(T, u8),
    W7(T, u8),
    W8(T, u8),
    W9(T, u8),
    W10(T, u8),
    W11(T, u8),
    W12(T, u8),
    W13(T, u8),
    W14(T, u8),
    W15(T, u8),
    W16(T, u8),
    W17(T, u8),
    W18(T, u8),
    W19(T, u8),
}

fn position(it: Plain) -> u8
    ensures { result ≡ 0 → it ≡ types.Plain.V0 }
{
    it as u8
}

fn discriminant(it: Spaced) -> i8
    ensures { result ≡ pos 0 → it ≡ types.Spaced.S2 }
{
    it as i8
}

fn is_third(it: Plain) -> bool
    ensures { result ≡ false → ¬ (it ≡ types.Plain.V3) }
{
    match it {
        Plain::V3 => true,
        _ => false,
    }
}

fn firsts(one: Plain, other: Plain) -> u8
    ensures { result ≡ 0 → ¬ (one ≡ types.Plain.V0) × ¬ (other ≡ types.Plain.V0) }
{
    let before = match one {
        Plain::V0 => 1,
        _ => 0,
    };
    let after = match other {
        Plain::V0 => 1,
        _ => 0,
    };
    before + after
}

fn held<T>(it: &Holding<T>) -> Option<u8>
    ensures { (value : T) (byte : ℕ) → it.now ≡ types.Holding.W2 value byte → result ≡ Some byte }
{
    match it {
        Holding::W2(_, byte) => Some(*byte),
        _ => None,
    }
}

fn tested_twice(it: &mut Holding<u32>) {
    match it {
        Holding::W1(word, _) => *word = 0,
        _ => {}
    }
    match it {
        Holding::W2(_, byte) => *byte = 0,
        _ => {}
    }
}

fn main() -> ExitCode {
    let mut holding = Holding::W2(1, 2);
    tested_twice(&mut holding);
    let is_right = position(Plain::V19) == 19
        && discriminant(Spaced::S0) == -6
        && is_third(Plain::V3)
        && firsts(Plain::V0, Plain::V1) == 1
        && held(&holding) == Some(0);
    ExitCode::from(if is_right { 42 } else { 1 })
}
