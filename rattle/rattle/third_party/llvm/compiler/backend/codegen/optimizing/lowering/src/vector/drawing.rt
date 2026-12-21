//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Shuffles by look-ups. Each pair of the operands' words is a table of 16 bytes, and each pair of
//! words of the result joins what it finds in the tables.

ghost { from Rattle.to_mid.specs.Internal.Existing use HasLong, IsSound, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Words.Cooking use HasParts, HasVector };
ghost { from Rattle.to_mid.specs.Internal.Words.Drawing use ArePlaces, drawn, place_of };
ghost { from Rattle.to_mid.specs.Internal.Words.Shuffling use AreInWords, ShowBoth, in_turn };
ghost { from Rattle.to_mid.specs.Internal.Words.Vectors use MakesWords, Yields, shuffled };
ghost { from Rattle.to_mid.specs.Internal.Words.Ways use FillsWords, IsPair };
ghost { from RattleLemmas.Quantifiers use All };

use super::lookups::found;
use super::shuffles::word_among;
use super::words::{both, in_lanes, twice};
use super::{Lanes, part};
use crate::builder::{Builder, number};
use crate::operator::long::Long;
use crate::scalar::bytes_in;
use crate::value::{Part, Value};
use ids::Class;
use machine::Width;
use mid::{BinOp, LaneOp};

/// A place that names no byte of a table.
const NOWHERE: u64 = 0xff;

/// Where the table has the byte that becomes byte `at` of the result. The last pair of words may
/// end past the result.
fn place(wanted: &[u32], w: Width, table: u32, at: u32) -> u64
    requires { All (λ n. n < 128) wanted.now }
    ensures value { result ≡ place_of w wanted.now table at }
    ensures small { result < 256 }
{
    let size = bytes_in(w);
    let lane = (at / size) as usize;
    if lane >= wanted.len() {
        return NOWHERE;
    }
    let from = wanted[lane] * size + at % size;
    if from / 16 == table {
        (from % 16) as u64
    } else {
        NOWHERE
    }
}

fn places(wanted: &[u32], w: Width, table: u32, index: u32) -> u64
    requires { All (λ n. n < 128) wanted.now × (index ≤ 64) }
    ensures { ArePlaces w wanted.now table index result }
{
    let mut bits = 0;
    for done in 0..8u32 {
        bits = bits * 256 + place(wanted, w, table, index * 8 + 7 - done);
    }
    bits
}

/// Adds what the table `at.0` has for the words `at.1` and `at.1 + 1`.
fn with_table(
    out: &mut Builder,
    wanted: &[u32],
    low: (Value, Lanes),
    high: (Value, Lanes),
    w: Width,
    at: (u32, u32),
    pair: Long,
) -> Long
    requires {
        HasVector out.old low.0 low.1
        × HasVector out.old high.0 high.1
        × All (λ n. n < low.1.count + high.1.count) wanted.now
        × ((at.0 < 64) × (at.1 < 64))
        × HasLong out.old pair
    }
    ensures value {
        AreInWords low high w
        → Yields out.old out.new (ShowBoth low high) λ _ regs it.
          let Has = λ (tables : ℕ).
            IsPair regs w
              (length wanted.now)
              at.1
              (drawn w wanted.now (in_turn it.first it.second low.1.count) tables) in
          Has at.0 pair → Has (at.0 + 1) result
    }
    ensures exists { MakesLong out.old out.new result }
{
    let first = places(wanted, w, at.0, at.1);
    let second = places(wanted, w, at.0, at.1 + 1);
    if first == u64::MAX && second == u64::MAX {
        return pair;
    }
    let words = Long {
        low: word_among(out, low, high, 2 * at.0),
        high: word_among(out, low, high, 2 * at.0 + 1),
    };
    let both_places = Long {
        low: number(first),
        high: number(second),
    };
    let named = in_lanes(out, both_places);
    let more = found(out, words, named);
    both(out, LaneOp::Each { op: BinOp::Or }, Width::W64, pair, more)
}

/// The words `index` and `index + 1`.
fn in_pair(
    out: &mut Builder,
    wanted: &[u32],
    low: (Value, Lanes),
    high: (Value, Lanes),
    w: Width,
    index: u32,
) -> Long
    requires {
        HasVector out.old low.0 low.1
        × HasVector out.old high.0 high.1
        × All (λ n. n < low.1.count + high.1.count) wanted.now
        × (index < 64)
    }
    ensures value {
        AreInWords low high w
        → Yields out.old out.new (ShowBoth low high) λ _ regs it.
          IsPair regs w
            (length wanted.now)
            index
            (shuffled it.first it.second low.1.count wanted.now)
            result
    }
    ensures exists { MakesLong out.old out.new result }
{
    let mut pair = twice(number(0));
    let tables = (low.1.size() + high.1.size() + 8) / 16;
    for table in 0..tables {
        pair = with_table(out, wanted, low, high, w, (table, index), pair);
    }
    pair
}

pub(super) fn drawn(
    out: &mut Builder,
    wanted: &[u32],
    low: (Value, Lanes),
    high: (Value, Lanes),
    made: Lanes,
) -> Vec<Part>
    requires {
        HasVector out.old low.0 low.1
        × HasVector out.old high.0 high.1
        × All (λ n. n < low.1.count + high.1.count) wanted.now
        × (length wanted.now ≡ made.count)
        × (made.count ≤ 64)
        × IsSound out.old
    }
    ensures value {
        AreInWords low high made.width × FillsWords made
        → MakesWords out.old out.new made result
            (ShowBoth low high)
            λ _ it. shuffled it.first it.second low.1.count wanted.now
    }
    ensures exists { HasParts out.old out.new result }
{
    let (mut parts, count) = (Vec::new(), made.size() / 8);
    let mut index: u32 = 0;
    while index < count {
        let pair = in_pair(out, wanted, low, high, made.width, index);
        parts.push(part(out, Class::Float, index * 8, 8, pair.low));
        index += 1;
        if index < count {
            parts.push(part(out, Class::Float, index * 8, 8, pair.high));
            index += 1;
        }
    }
    parts
}
