// Modified by Anthropic, 2026-12-14

//! Swizzles of bytes in tables of 16.

ghost { from Rattle.to_mid.specs.Internal.Existing use HasLong, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Words.Cooking use HasSide };
ghost { from Rattle.to_mid.specs.Internal.Words.Vectors use ShowAll, Yields, swizzled };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Ways use
    FillsWords, Finds, IsOfBytes, IsPair, LooksUp, SuitsLookup, first_word
};
ghost { from Rattle.to_mid.types use vector-Side as Side };
ghost { from RattleLemmas.Tests use IsTrue };

use super::words::{both, line, pair_at, twice};
use super::{Lanes, Side};
use crate::builder::{Builder, number};
use crate::operator::long::Long;
use crate::value::Value;
use ids::Class;
use machine::Width;
use mid::{BinOp, LaneOp, VectorOp};

/// A clamped sum with this sends an index past the table to 128 or more, which names no byte.
const PAST: u64 = 0x7070_7070_7070_7070;

pub(super) fn is_of_bytes(block: Option<u32>, table: Lanes, by: Lanes, made: Lanes) -> bool
    requires { made.count ≤ 64 }
    ensures { IsTrue result → IsOfBytes block table by made × FillsWords made }
{
    block.unwrap_or(table.count) == 16
        && table.width == Width::W8
        && by.width == Width::W8
        && made.width == Width::W8
        && made.fills_words()
}

/// Where the table for a pair of words starts.
fn first_word(block: Option<u32>, index: u32) -> u32
    ensures value { result ≡ first_word block index }
    ensures near { result ≤ index }
{
    match block {
        Some(_) => index,
        None => 0,
    }
}

/// The words `index` and `index + 1`.
pub(super) fn in_pair(
    out: &mut Builder,
    block: Option<u32>,
    value: Value,
    lanes: Lanes,
    by: Side,
    made: Lanes,
    index: u32,
) -> Long
    requires { HasSide out.old (Side.Lanes value lanes) × HasSide out.old by × (index < 64) }
    ensures value {
        let table = Side.Lanes value lanes in
        SuitsLookup made block lanes by × FillsWords made × (index % 2 ≡ 0)
        → Yields out.old out.new
            (λ world regs. ShowAll world regs table by table)
            λ _ regs it.
              IsPair regs made.width made.count index
                (swizzled block lanes.count it.first it.second)
                result
    }
    ensures exists { MakesLong out.old out.new result }
{
    let table = pair_at(out, Side::Lanes(value, lanes), first_word(block, index));
    let indices = pair_at(out, by, index);
    looked_up(out, table, indices)
}

fn looked_up(out: &mut Builder, table: Long, indices: Long) -> Long
    requires { HasLong out.old table × HasLong out.old indices }
    ensures value { LooksUp out.old out.new table indices result }
    ensures exists { MakesLong out.old out.new result }
{
    let clamped = LaneOp::Vector {
        op: VectorOp::AddClamped,
    };
    let at = both(out, clamped, Width::W8, indices, twice(number(PAST)));
    found(out, table, at)
}

/// Each pair of lines reads both words of both operands, so that each stays in one register.
pub(super) fn found(out: &mut Builder, table: Long, at: Long) -> Long
    requires { HasLong out.old table × HasLong out.old at }
    ensures value { Finds out.old out.new table at result }
    ensures exists { MakesLong out.old out.new result }
{
    let (in_low, in_high) = (
        LaneOp::Lookup { high: false },
        LaneOp::Lookup { high: true },
    );
    let own = Long {
        low: line(out, Class::Float, in_low, Width::W8, table.low, at.low),
        high: line(out, Class::Float, in_high, Width::W8, table.high, at.high),
    };
    let across = Long {
        low: line(out, Class::Float, in_high, Width::W8, table.high, at.low),
        high: line(out, Class::Float, in_low, Width::W8, table.low, at.high),
    };
    both(out, LaneOp::Each { op: BinOp::Or }, Width::W64, own, across)
}
