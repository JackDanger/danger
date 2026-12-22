// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The values that operands take.

use mir::{Format, IntTy, Ty};

/// Each pool but `Distinct` repeats with this period, which no count of lanes divides.
pub const PERIOD: u32 = 17;

/// An operand starts within the first period.
pub const POOL_LANES: u32 = PERIOD + 64;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Pool {
    /// The ends of the type's range, and for floats zeros, infinities and NaNs.
    Edges,
    Distinct,
    /// Strict arithmetic on one of these and then one of `Lower` is defined.
    Upper,
    Lower,
    /// Neither 0 nor -1.
    Divisors,
    /// To shift so many bits by, with any beyond.
    Amounts(u32),
    Below(u32),
    /// Into a table of so many lanes, with some past it.
    Indices(u32),
    /// The values that a plain cast takes to this type.
    Exact(Ty),
    /// Floats whose whole part fits this type.
    Truncated(Ty),
    /// Floats around the ends of this type.
    Around(Ty),
}

pub fn bits_in(ty: Ty) -> u32 {
    match ty {
        Ty::Int(int) => int.width(),
        Ty::Float(Format::Binary32) | Ty::MaybeNan(Format::Binary32) => 32,
        _ => 64,
    }
}

pub fn is_signed(ty: Ty) -> bool {
    match ty {
        Ty::Int(int) => int.is_signed(),
        _ => ty == Ty::Isize,
    }
}

pub fn format_of(ty: Ty) -> Option<Format> {
    match ty {
        Ty::Float(format) | Ty::MaybeNan(format) => Some(format),
        _ => None,
    }
}

fn ones(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}

pub fn mixed(seed: u64) -> u64 {
    let first = seed.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let second = (first ^ (first >> 29)).wrapping_mul(0xDDB8_10DC_AD90_B4DD);
    second ^ (second >> 32)
}

/// The bits of a lane.
pub fn value(pool: Pool, ty: Ty, lane: u32) -> u64 {
    let (width, at) = (bits_in(ty), lane % PERIOD);
    let bits = match (pool, format_of(ty)) {
        (Pool::Distinct, _) => mixed(lane as u64) << 8 | (lane as u64 * 37 + 11) & 0xFF,
        (_, Some(format)) => float_value(pool, format, at),
        (_, None) => integer_value(pool, ty, at),
    };
    bits & ones(width)
}

fn integer_value(pool: Pool, ty: Ty, at: u32) -> u64 {
    let width = bits_in(ty);
    let (random, half) = (mixed(at as u64 + 100), 1u64 << (width / 2 - 1));
    let most = ones(width - is_signed(ty) as u32);
    match pool {
        Pool::Upper => half + random % (half / 4),
        Pool::Lower if is_signed(ty) && at % 3 == 1 => 0u64.wrapping_sub(random % half),
        Pool::Lower if at == 0 => 0,
        Pool::Lower => random % half,
        Pool::Divisors => {
            let bits = edge(width, at) & ones(width);
            if bits == 0 || bits == ones(width) {
                3
            } else {
                bits
            }
        }
        Pool::Amounts(shifted) => amount(shifted as u64, width, at),
        Pool::Below(end) if at == 1 => end as u64 - 1,
        Pool::Below(end) => at as u64 * 7 % end as u64,
        Pool::Indices(end) => index(end as u64, at) & most,
        Pool::Exact(to) => exact(ty, to, at),
        _ => edge(width, at),
    }
}

fn edge(width: u32, at: u32) -> u64 {
    let sign = 1u64 << (width - 1);
    match at {
        0 => 0,
        1 => u64::MAX,
        2 => sign,
        3 => sign - 1,
        4 => 1,
        5 => sign + 1,
        6 => u64::MAX - 1,
        7 => sign >> 1,
        8 => 1 << (width / 2),
        9 => (1 << (width / 2)) - 1,
        10 => 1 << (width / 2 - 1),
        11 => 0u64.wrapping_sub(1 << (width / 2 - 1)),
        12 => 0x8080_8080_8080_8080,
        13 => 0x7F80_FF00_7FFF_807F,
        _ => mixed(at as u64),
    }
}

fn amount(shifted: u64, width: u32, at: u32) -> u64 {
    match at {
        0 => 0,
        1 => shifted - 1,
        2 => shifted,
        3 => shifted + 1,
        4 => 1,
        5 => u64::MAX,
        6 => 1 << (width - 1),
        7 => 2 * shifted - 1,
        8 => 2 * shifted,
        9 => shifted / 2,
        10 => (1 << (width - 1)) + 3,
        11 => 0x1_0000_0102,
        12 => 31,
        13 => 33,
        _ => mixed(at as u64),
    }
}

fn index(end: u64, at: u32) -> u64 {
    match at {
        0 => 0,
        1 => end - 1,
        2 => end,
        3 => u64::MAX,
        4 => 128,
        5 => 127,
        6 => 16 + 1,
        7 => 0x1_0000_0100,
        8 => 128 + 9,
        9 => 112 + 2,
        10 => 8,
        11 => 15,
        _ => mixed(at as u64) % end,
    }
}

/// An edge of the narrower range.
fn exact(from: Ty, to: Ty, at: u32) -> u64 {
    let room = match format_of(to) {
        Some(Format::Binary32) => 24,
        Some(Format::Binary64) => 53,
        None => bits_in(to) - is_signed(to) as u32,
    };
    let room = room.min(bits_in(from) - is_signed(from) as u32);
    let has_negatives = is_signed(from) && (is_signed(to) || format_of(to).is_some());
    let magnitude = edge(room, at / 2) & ones(room);
    if has_negatives && at % 2 == 1 {
        !magnitude
    } else {
        magnitude
    }
}

/// 1 and so many 256ths, times a power of two.
fn float(format: Format, is_negative: bool, exponent: i32, fraction: u64) -> u64 {
    match format {
        Format::Binary32 =>
            (is_negative as u64) << 31 | ((exponent + 127) as u64) << 23 | fraction << 15,
        Format::Binary64 =>
            (is_negative as u64) << 63 | ((exponent + 1023) as u64) << 52 | fraction << 44,
    }
}

fn float_value(pool: Pool, format: Format, at: u32) -> u64 {
    let random = mixed(at as u64 + 200);
    match pool {
        Pool::Upper | Pool::Lower | Pool::Divisors => {
            float(format, at % 2 == 1, at as i32 - 5, random & 0xFF)
        }
        Pool::Exact(to) if format_of(to).is_some() => {
            float(format, at % 2 == 1, at as i32 - 5, random & 0xFF)
        }
        Pool::Exact(_) if at == 0 => 0,
        Pool::Exact(to) => {
            let exponent = (at * 3 % (bits_in(to) - 1).min(24)) as i32;
            let fraction = if exponent >= 2 { random & 0xC0 } else { 0 };
            float(format, is_signed(to) && at % 2 == 1, exponent, fraction)
        }
        Pool::Truncated(to) => truncated(format, to, at),
        Pool::Around(to) if at < 10 => {
            let end = (bits_in(to) - at % 2) as i32;
            let near = float(format, at / 2 % 2 == 1, end, 0);
            if at < 4 {
                near
            } else if at < 8 {
                near - 1
            } else {
                near + 1
            }
        }
        Pool::Around(_) => float_edge(format, at - 10),
        _ => float_edge(format, at),
    }
}

fn truncated(format: Format, to: Ty, at: u32) -> u64 {
    let end = (bits_in(to) - is_signed(to) as u32) as i32;
    match at {
        0 => 0,
        1 => float(format, false, end, 0) - 1,
        2 if is_signed(to) => float(format, true, end, 0),
        2 | 3 => float(format, true, 0, 0) - 1,
        4 => float(format, false, end - 1, 0),
        5 => float(format, false, end - 1, 0) - 1,
        6 => float(format, true, -1, 0),
        7 => 1,
        _ => {
            let exponent = (at as i32 * 5) % end;
            float(
                format,
                is_signed(to) && at % 2 == 1,
                exponent,
                mixed(at as u64) & 0xFF,
            )
        }
    }
}

fn float_edge(format: Format, at: u32) -> u64 {
    let top = if format == Format::Binary32 {
        128
    } else {
        1024
    };
    match at {
        0 => 0,
        1 => float(format, false, top, 0x80),
        2 => float(format, true, 1 - top, 0),
        3 => float(format, false, top, 0),
        4 => float(format, true, 0, 0x80),
        5 => float(format, true, top, 0),
        6 => float(format, false, 0, 0),
        7 => float(format, true, top, 0) + 1,
        8 => 1,
        9 => float(format, false, top, 0) - 1,
        10 => float(format, false, 1, 0x40),
        11 => float(format, false, -1, 0),
        12 => float(format, true, -1, 0) - 1,
        13 => float(format, true, top, 0xC1),
        14 => float(format, false, 2 - top, 0),
        15 => float(format, false, 24, 1) + 1,
        _ => float(format, true, 100, 0x33) + 0x1234,
    }
}

/// A pool's lanes, as they lie in memory.
pub fn words(pool: Pool, ty: Ty) -> Vec<u64> {
    let (mut words, width) = (vec![0u64; POOL_LANES as usize], bits_in(ty));
    for lane in 0..POOL_LANES {
        let at = lane * width;
        words[at as usize / 64] |= value(pool, ty, lane) << (at % 64);
    }
    words
}

pub fn type_name(ty: Ty) -> &'static str {
    match ty {
        Ty::Int(IntTy::U8) => "u8",
        Ty::Int(IntTy::U16) => "u16",
        Ty::Int(IntTy::U32) => "u32",
        Ty::Int(IntTy::U64) => "u64",
        Ty::Int(IntTy::I8) => "i8",
        Ty::Int(IntTy::I16) => "i16",
        Ty::Int(IntTy::I32) => "i32",
        Ty::Int(IntTy::I64) => "i64",
        Ty::Usize => "usize",
        Ty::Isize => "isize",
        Ty::Float(Format::Binary32) => "f32",
        Ty::Float(Format::Binary64) => "f64",
        Ty::MaybeNan(Format::Binary32) => "m32",
        Ty::MaybeNan(Format::Binary64) => "m64",
        _ => "other",
    }
}
