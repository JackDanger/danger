// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shuffles in which each word comes from two words of the operands by one line.

ghost { from Rattle.lanes_theory.specs.Lane use per };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use VectorOp };
ghost { from Rattle.o3_tracking.specs.Operations use bytes_in };
ghost { from Rattle.to_mid.specs.Internal.Existing use IsSound, Makes };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use floats_of };
ghost { from Rattle.to_mid.specs.Internal.Words.Cooking use HasParts, HasVector };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Shuffling use
    AllLead, AreInWords, IsFollowed, IsOnTwo, IsOpen, Leads, ShowBoth, in_turn, source
};
ghost { from Rattle.to_mid.specs.Internal.Words.Vectors use MakesWords, Yields, shuffled };
ghost { from Rattle.to_mid.specs.Internal.Words.Ways use IsWord };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::words::{line, word_at};
use super::{Lanes, part};
use crate::builder::{Builder, Word};
use crate::scalar::bytes_in;
use crate::value::{Part, Value};
use ids::Class;
use machine::Width;
use mid::{LaneOp, VectorOp};

/// How a word comes from the operands' words, which are counted through.
#[derive(Clone, Copy)]
pub(crate) enum Road {
    Same(u32),
    /// From so many lanes into a word, and on into another.
    Slide(u32, u32, u32),
    /// The lanes of two low halves in turn, or of two high halves.
    Zip(bool, u32, u32),
    /// Two of the four halves of two words.
    Pick(u32, u32, u32, u32),
}

pub(super) fn per(w: Width) -> u32
    ensures { result ≡ per w }
{
    match w {
        Width::W8 => 8,
        Width::W16 => 4,
        Width::W32 => 2,
        Width::W64 => 1,
    }
}

fn source(road: Road, w: Width, place: u32) -> u32
    requires { IsOpen w road × (place < 8) }
    ensures { result ≡ source road w place }
{
    match road {
        Road::Same(word) => word * per(w) + place,
        Road::Slide(skipped, lhs, rhs) => {
            let taken = skipped + place;
            if taken < per(w) {
                lhs * per(w) + taken
            } else {
                rhs * per(w) + (taken - per(w))
            }
        }
        Road::Zip(is_high, lhs, rhs) => {
            let word = if place % 2 == 0 { lhs } else { rhs };
            let half = if is_high { per(w) / 2 } else { 0 };
            word * per(w) + half + place / 2
        }
        Road::Pick(low, high, lhs, rhs) => {
            let taken = if place == 0 { low } else { high };
            if taken < 2 {
                lhs * 2 + taken
            } else {
                rhs * 2 + (taken - 2)
            }
        }
    }
}

fn leads(road: Road, w: Width, wanted: &[u32], word: u32) -> bool
    requires { IsOpen w road × (word < 64) × (word * per w + per w ≤ length wanted.now) }
    ensures { IsTrue result → Leads w wanted.now word road }
{
    let count = per(w);
    for place in 0..count {
        if wanted[(word * count + place) as usize] != source(road, w, place) {
            return false;
        }
    }
    true
}

/// Halves that lie in one pair of words are taken from that pair, so that the lines for two words
/// may read one register.
fn pick(first: u32, second: u32) -> Road
    requires { (first < 128) × (second < 128) }
    ensures { IsOpen Width.W32 result }
{
    if first / 4 == second / 4 {
        Road::Pick(first % 4, second % 4, first / 4 * 2, first / 4 * 2 + 1)
    } else {
        Road::Pick(first % 2, 2 + second % 2, first / 2, second / 2)
    }
}

fn road(w: Width, wanted: &[u32], word: u32) -> Option<Road>
    requires {
        All (λ n. n < 128) wanted.now × (word < 64) × (word * per w + per w ≤ length wanted.now)
    }
    ensures { IfSome result λ it. IsOpen w it × Leads w wanted.now word it }
{
    let count = per(w);
    let (first, last) = (
        wanted[(word * count) as usize],
        wanted[(word * count + count - 1) as usize],
    );
    let (at, skipped) = (first / count, first % count);
    if leads(Road::Same(at), w, wanted, word) {
        return Some(Road::Same(at));
    }
    let zip = Road::Zip(skipped != 0, at, last / count);
    let is_picked = w == Width::W32 && first / 4 == last / 4;
    if count > 1 && !is_picked && leads(zip, w, wanted, word) {
        return Some(zip);
    }
    let other = if w == Width::W32 {
        pick(first, last)
    } else {
        Road::Slide(skipped, at, last / count)
    };
    if leads(other, w, wanted, word) {
        Some(other)
    } else {
        None
    }
}

/// One for each word, if each has one.
pub(super) fn roads(wanted: &[u32], made: Lanes) -> Option<Vec<Road>>
    requires {
        All (λ n. n < 128) wanted.now × (length wanted.now ≡ made.count) × (made.count ≤ 64)
    }
    ensures {
        IfSome result λ it.
          All (IsOpen made.width) it
          × AllLead made.width wanted.now it
          × (length it * 8 ≡ made.count * bytes_in made.width)
    }
{
    if !made.fills_words() {
        return None;
    }
    let (mut roads, count) = (Vec::new(), made.size() / 8);
    for word in 0..count {
        roads.push(road(made.width, wanted, word)?);
    }
    Some(roads)
}

pub(super) fn word_among(
    out: &mut Builder,
    low: (Value, Lanes),
    high: (Value, Lanes),
    index: u32,
) -> Word
    requires { HasVector out.old low.0 low.1 × HasVector out.old high.0 high.1 × (index ≤ 128) }
    ensures value {
        (w : _)
        → AreInWords low high w
        → Yields out.old out.new (ShowBoth low high) λ _ regs it.
          IsWord w
            (low.1.count + high.1.count)
            index
            (in_turn it.first it.second low.1.count)
            (operand regs result)
    }
    ensures exists { Makes out.old out.new result }
{
    let in_low = low.1.size() / 8;
    if index < in_low {
        word_at(out, low.0, low.1, index)
    } else {
        word_at(out, high.0, high.1, index - in_low)
    }
}

fn on_two(
    out: &mut Builder,
    op: (LaneOp, Width),
    low: (Value, Lanes),
    high: (Value, Lanes),
    words: (u32, u32),
) -> Word
    requires {
        HasVector out.old low.0 low.1
        × HasVector out.old high.0 high.1
        × (words.0 ≤ 128)
        × (words.1 ≤ 128)
    }
    ensures value {
        (w : _)
        → AreInWords low high w
        → Yields out.old out.new (ShowBoth low high) λ world regs it.
          IsOnTwo
            (floats_of world)
            w
            (low.1.count + high.1.count)
            (in_turn it.first it.second low.1.count)
            op words
            (operand regs result)
    }
    ensures exists { Makes out.old out.new result }
{
    let lhs = word_among(out, low, high, words.0);
    let rhs = word_among(out, low, high, words.1);
    line(out, Class::Float, op.0, op.1, lhs, rhs)
}

fn zip(is_high: bool) -> VectorOp
    ensures { result ≡ cond is_high VectorOp.ZipHigh VectorOp.ZipLow }
{
    if is_high {
        VectorOp::ZipHigh
    } else {
        VectorOp::ZipLow
    }
}

fn follow(
    out: &mut Builder,
    road: Road,
    low: (Value, Lanes),
    high: (Value, Lanes),
    w: Width,
) -> Word
    requires { HasVector out.old low.0 low.1 × HasVector out.old high.0 high.1 × IsOpen w road }
    ensures value {
        AreInWords low high w
        → Yields out.old out.new (ShowBoth low high) λ _ regs it.
          IsFollowed w
            (low.1.count + high.1.count)
            (in_turn it.first it.second low.1.count)
            road
            (operand regs result)
    }
    ensures exists { Makes out.old out.new result }
{
    match road {
        Road::Same(word) => word_among(out, low, high, word),
        Road::Slide(skipped, lhs, rhs) => {
            let skip = (skipped * bytes_in(w)) as u8;
            on_two(
                out,
                (LaneOp::Slide { skip }, Width::W64),
                low,
                high,
                (lhs, rhs),
            )
        }
        Road::Zip(is_high, lhs, rhs) => {
            let op = zip(is_high);
            on_two(out, (LaneOp::Vector { op }, w), low, high, (lhs, rhs))
        }
        Road::Pick(first, second, lhs, rhs) => {
            let op = LaneOp::Pick {
                low: first as u8,
                high: second as u8,
            };
            on_two(out, (op, w), low, high, (lhs, rhs))
        }
    }
}

pub(super) fn are_in_words(low: (Value, Lanes), high: (Value, Lanes), w: Width) -> bool
    requires { (low.1.count ≤ 64) × (high.1.count ≤ 64) }
    ensures { IsTrue result → AreInWords low high w }
{
    low.1.width == w && high.1.width == w && low.1.fills_words() && high.1.fills_words()
}

pub(super) fn followed(
    out: &mut Builder,
    roads: &[Road],
    low: (Value, Lanes),
    high: (Value, Lanes),
    made: Lanes,
) -> Vec<Part>
    requires exist {
        HasVector out.old low.0 low.1 × HasVector out.old high.0 high.1 × IsSound out.old
    }
    requires lead {
        All (IsOpen made.width) roads.now
        × (length roads.now * 8 ≡ made.count * bytes_in made.width)
        × (made.count ≤ 64)
    }
    ensures value {
        (wanted : _)
        → AreInWords low high made.width × AllLead made.width wanted roads.now
        → All (λ n. n < low.1.count + high.1.count) wanted × (length wanted ≡ made.count)
        → MakesWords out.old out.new made result
            (ShowBoth low high)
            λ _ it. shuffled it.first it.second low.1.count wanted
    }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for index in 0..roads.len() {
        let word = follow(out, roads[index], low, high, made.width);
        parts.push(part(out, Class::Float, index as u32 * 8, 8, word));
    }
    parts
}
