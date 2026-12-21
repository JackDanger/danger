//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Masks from the bits of a number.

ghost { from Rattle.o3_lanes.specs.Lanes use bit_picks };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Words.Vectors use Shows, Yields };
ghost { from Rattle.to_mid.specs.Internal.Words.Ways use IsPair, SpreadsBits, ones_by_bit };
ghost { from Rattle.to_mid.types use vector-Side as Side };

use super::words::{both, line};
use crate::builder::{Builder, Word, number, word};
use crate::operator::long::Long;
use crate::scalar::bytes_in;
use ids::Class;
use machine::Width;
use mid::{BinOp, Cond, LaneOp, VectorOp};

/// Each lane has the bit that it tests.
fn picks(w: Width) -> (u64, u64)
    ensures { (result.0 ≡ bit_picks w 0) × (result.1 ≡ bit_picks w 1) }
{
    match w {
        Width::W8 => (0x8040_2010_0804_0201, 0x8040_2010_0804_0201),
        Width::W16 => (0x0008_0004_0002_0001, 0x0080_0040_0020_0010),
        Width::W32 => (0x0000_0002_0000_0001, 0x0000_0008_0000_0004),
        Width::W64 => (1, 2),
    }
}

/// Bytes get the byte for their word. Wider lanes all get the low bits.
fn spread(out: &mut Builder, bits: Word, w: Width) -> Long
    requires { Has out.old bits }
    ensures value { SpreadsBits out.old out.new w bits result }
    ensures exists { MakesLong out.old out.new result }
{
    let (first, second) = (VectorOp::SpreadLow, VectorOp::SpreadHigh);
    if w != Width::W8 {
        let low = line(
            out,
            Class::Float,
            LaneOp::Vector { op: first },
            w,
            bits,
            bits,
        );
        let high = line(
            out,
            Class::Float,
            LaneOp::Vector { op: second },
            w,
            bits,
            bits,
        );
        return Long { low, high };
    }
    let (zip, rest) = (
        LaneOp::Vector {
            op: VectorOp::ZipLow,
        },
        LaneOp::Vector {
            op: VectorOp::ZipHigh,
        },
    );
    let twice = line(out, Class::Float, zip, Width::W8, bits, bits);
    let four = line(out, Class::Float, zip, Width::W16, twice, twice);
    let low = line(out, Class::Float, zip, Width::W32, four, four);
    let high = line(out, Class::Float, rest, Width::W32, four, four);
    Long { low, high }
}

/// The words `index` and `index + 1`, with all ones in each lane whose bit is set.
pub(super) fn masks(out: &mut Builder, bits: Word, w: Width, index: u32) -> Long
    requires { Has out.old bits × (index < 64) }
    ensures value {
        (total own : _)
        → total ≤ 64
        → Yields out.old out.new
            (λ world regs. Shows world regs (Side.Scalar bits own))
            λ _ regs numbers. IsPair regs w total index (ones_by_bit w numbers) result
    }
    ensures exists { MakesLong out.old out.new result }
{
    let first = index * (8 / bytes_in(w));
    let rest = out.whole(BinOp::Shr, bits, number(first as u64));
    let own = spread(out, rest, w);

    // Selection joins lines on different numbers only if these are in registers.
    let (low, high) = picks(w);
    let wanted = Long {
        low: word(out.copy(Class::Float, number(low))),
        high: word(out.copy(Class::Float, number(high))),
    };
    let found = both(out, LaneOp::Each { op: BinOp::And }, w, own, wanted);
    both(out, LaneOp::Test { cond: Cond::Eq }, w, found, wanted)
}
