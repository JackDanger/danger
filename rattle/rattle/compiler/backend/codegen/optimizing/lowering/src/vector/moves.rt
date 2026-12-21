// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moving lanes, and folding them.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mir.specs.Meaning use binary_op_of, operand_of, option_of };
ghost { use Rattle.o3_tracking.specs.Operations as Words };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, IsSet as IsSet_, IsSound, Knows, Makes, Stays, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use floats_of };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Cooking use
    FitsBlock, HasParts, HasVector, IsCounted, reduces, replaced
};
ghost { use Rattle.to_mid.specs.Internal.Words.Scalars };
ghost { from Rattle.to_mid.specs.Internal.Words.Shuffling use Shuffles };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Vectors use
    Bits, CanFold, HasLanes, IsSideOf, MakesLanes, ShowAll, Yields, YieldsWord, chosen, folded,
    shuffled, swizzled
};
ghost { from Rattle.to_mid.specs.Internal.Words.Ways use Swizzles };
ghost { from Rattle.to_mid.types use vector-Side as Side };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::lanes::{covers_binary, is_index, lane, lane_part};
use super::lookups::is_of_bytes;
use super::words::{Way, each_word};
use super::{
    Lanes, Side, decline, drawing, folds, set_parts, set_scalar, shuffles, side, target_lanes,
    vector_in,
};
use crate::assign::scalar_binary;
use crate::builder::{Builder, Word, number};
use crate::function::Lowering;
use crate::scalar::Scalar;
use crate::value::{Part, Value};
use machine::Width;
use mir::{BinaryOp, List, Local, Operand};

fn scalar_in(pass: &Lowering<'_>, operand: Operand) -> Option<(Word, Width)>
    requires { IsSet_ pass.now × Knows pass.now (named_by operand) }
    ensures value { IfSome result λ it. IsSideOf pass.now operand (Side.Scalar it.0 it.1) }
    ensures exists { IfSome result λ it. Has pass.now.out it.0 }
{
    match side(pass, operand, 0)? {
        Side::Scalar(word, width) => Some((word, width)),
        Side::Lanes(..) => None,
    }
}

pub(super) fn lane_indices<level l>(pass: &mut Lowering<'_>, local: Local)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc local) }
    ensures value { LowersStatement pass.old pass.new (Mir.vector local Mir.lane_indices) }
    ensures exists { Stays pass.old pass.new }
{
    let Some(made) = target_lanes(pass, local) else {
        return decline(pass);
    };
    let parts = counted(&mut pass.out, made);
    set_parts(pass, local, &parts);
}

fn counted(out: &mut Builder, made: Lanes) -> Vec<Part>
    requires { IsSound out.old × (made.count ≤ 64) }
    ensures value { IsCounted out.old out.new made result }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for index in 0..made.count {
        parts.push(lane_part(out, made, index, number(index as u64)));
    }
    parts
}

pub(super) fn fold<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    op: BinaryOp,
    start: Operand,
    source: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by start)
        × Knows pass.old (named_by source)
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.vector local (Mir.fold (binary_op_of op) (operand_of start) (operand_of source)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let (Some((value, lanes)), Some((first, width))) = (
        vector_in(pass, source),
        scalar_in(pass, start),
    ) else {
        return decline(pass);
    };
    let kind = lanes.kind;
    if matches!(kind, Scalar::Long(_)) || !covers_binary(kind, op) || !reduces(op) {
        return decline(pass);
    }
    let total = folded_somehow(&mut pass.out, op, kind, (first, width), value, lanes);
    set_scalar(pass, local, total);
}

fn reduces(op: BinaryOp) -> bool
    ensures { result ≡ reduces op }
{
    matches!(
        op,
        BinaryOp::Add(_)
            | BinaryOp::Sub(_)
            | BinaryOp::Mul(_)
            | BinaryOp::Min(_)
            | BinaryOp::Max(_)
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
    )
}

fn folded_somehow(
    out: &mut Builder,
    op: BinaryOp,
    kind: Scalar,
    first: (Word, Width),
    value: Value,
    lanes: Lanes,
) -> Word
    requires {
        HasVector out.old value lanes
        × Has out.old first.0
        × (Scalars.is_long kind ≡ false)
        × (Scalars.covers_binary kind op ≡ true)
    }
    ensures value {
        let start = Side.Scalar first.0 first.1 in
        YieldsWord out.old out.new result
          (λ world regs it.
            ShowAll world regs start (Side.Lanes value lanes) start it
            × CanFold (floats_of world) kind op (it.first 0) it.second lanes.count)
          λ world it. folded (floats_of world) kind op (it.first 0) it.second lanes.count
    }
    ensures exists { Makes out.old out.new result }
{
    if let Some(by) = folds::line_for(op, kind, first.1, lanes) {
        return folds::folded(out, by, first.0, value, lanes);
    }
    folded(out, op, kind, first, value, lanes)
}

fn folded(
    out: &mut Builder,
    op: BinaryOp,
    kind: Scalar,
    first: (Word, Width),
    value: Value,
    lanes: Lanes,
) -> Word
    requires {
        HasVector out.old value lanes
        × Has out.old first.0
        × (Scalars.is_long kind ≡ false)
        × (Scalars.covers_binary kind op ≡ true)
    }
    ensures value {
        let start = Side.Scalar first.0 first.1 in
        YieldsWord out.old out.new result
          (λ world regs it.
            ShowAll world regs start (Side.Lanes value lanes) start it
            × CanFold (floats_of world) kind op (it.first 0) it.second lanes.count)
          λ world it. folded (floats_of world) kind op (it.first 0) it.second lanes.count
    }
    ensures exists { Makes out.old out.new result }
{
    let mut total = first.0;
    for index in 0..lanes.count {
        let next = lane(out, value, lanes, index);
        total = scalar_binary(out, op, kind, total, next);
    }
    total
}

/// The lane that `index` names among `count` from `first` on, or else 0.
fn chosen(
    out: &mut Builder,
    value: Value,
    lanes: Lanes,
    first: u32,
    count: u32,
    index: Word,
) -> Word
    requires { HasVector out.old value lanes × Has out.old index × (first + count ≤ lanes.count) }
    ensures value {
        Yields out.old out.new
          (λ world regs bits.
            HasLanes world regs value lanes.count (Words.bytes_in lanes.width) bits
            × (operand regs index < 2 ^ 64))
          λ _ regs bits. operand regs result ≡ chosen bits first count (operand regs index)
    }
    ensures exists { Makes out.old out.new result }
{
    if let Word::Imm { bits } = index {
        if bits < count as u64 {
            return lane(out, value, lanes, first + bits as u32);
        }
        return number(0);
    }
    let mut found = number(0);
    for each in 0..count {
        let own = lane(out, value, lanes, first + each);
        found = out.select(lanes.kind.class(), is_index(index, each), own, found);
    }
    found
}

pub(super) fn get_lane<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    source: Operand,
    index: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by source)
        × Knows pass.old (named_by index)
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.vector local (Mir.get_lane (operand_of source) (operand_of index)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let (Some((value, lanes)), Some((place, _))) = (vector_in(pass, source), scalar_in(pass, index))
    else {
        return decline(pass);
    };
    let found = chosen(&mut pass.out, value, lanes, 0, lanes.count, place);
    set_scalar(pass, local, found);
}

pub(super) fn set_lane<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    source: Operand,
    index: Operand,
    new: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by source)
        × Knows pass.old (named_by index)
        × Knows pass.old (named_by new)
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.vector local (Mir.set_lane (operand_of source) (operand_of index) (operand_of new)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let (Some(made), Some((value, lanes))) = (target_lanes(pass, local), vector_in(pass, source))
    else {
        return decline(pass);
    };
    let (Some(place), Some(other)) = (scalar_in(pass, index), scalar_in(pass, new)) else {
        return decline(pass);
    };
    if lanes.count != made.count {
        return decline(pass);
    }
    let parts = replaced(&mut pass.out, value, lanes, place, other, made);
    set_parts(pass, local, &parts);
}

fn replaced(
    out: &mut Builder,
    value: Value,
    lanes: Lanes,
    place: (Word, Width),
    other: (Word, Width),
    made: Lanes,
) -> Vec<Part>
    requires {
        HasVector out.old value lanes
        × Has out.old place.0
        × Has out.old other.0
        × (lanes.count ≡ made.count)
    }
    ensures value {
        MakesLanes out.old out.new made result
          (λ world regs.
            ShowAll world regs
              (Side.Lanes value lanes)
              (Side.Scalar place.0 place.1)
              (Side.Scalar other.0 other.1))
          λ _. replaced
    }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for each in 0..made.count {
        let old = lane(out, value, lanes, each);
        let bits = out.select(lanes.kind.class(), is_index(place.0, each), other.0, old);
        parts.push(lane_part(out, made, each, bits));
    }
    parts
}

pub(super) fn shuffle<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    first: Operand,
    second: Operand,
    indices: List<'_, u32>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by first)
        × Knows pass.old (named_by second)
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.vector local (Mir.shuffle (operand_of first) (operand_of second) indices))
    }
    ensures exists { Stays pass.old pass.new }
{
    let (Some(made), Some(low), Some(high)) = (
        target_lanes(pass, local),
        vector_in(pass, first),
        vector_in(pass, second),
    ) else {
        return decline(pass);
    };
    let Some(wanted) = all_below(indices, low.1.count + high.1.count) else {
        return decline(pass);
    };
    if wanted.len() != made.count as usize {
        return decline(pass);
    }
    let parts = shuffled_somehow(&mut pass.out, low, high, &wanted, made);
    set_parts(pass, local, &parts);
}

fn shuffled_somehow(
    out: &mut Builder,
    low: (Value, Lanes),
    high: (Value, Lanes),
    wanted: &[u32],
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
    ensures value { Shuffles low high out.old out.new made result wanted.now }
    ensures exists { HasParts out.old out.new result }
{
    if shuffles::are_in_words(low, high, made.width) && made.fills_words() {
        if let Some(roads) = shuffles::roads(wanted, made) {
            return shuffles::followed(out, &roads, low, high, made);
        }
        return drawing::drawn(out, wanted, low, high, made);
    }
    shuffled(out, low, high, wanted, made)
}

fn all_below(indices: List<'_, u32>, end: u32) -> Option<Vec<u32>>
    ensures { IfSome result λ it. (it ≡ indices) × All (λ n. n < end) it }
{
    let mut all = Vec::new();
    for index in indices {
        if index >= end {
            return None;
        }
        all.push(index);
    }
    Some(all)
}

fn shuffled(
    out: &mut Builder,
    low: (Value, Lanes),
    high: (Value, Lanes),
    wanted: &[u32],
    made: Lanes,
) -> Vec<Part>
    requires {
        HasVector out.old low.0 low.1
        × HasVector out.old high.0 high.1
        × All (λ n. n < low.1.count + high.1.count) wanted.now
        × (length wanted.now ≡ made.count)
        × (made.count ≤ 64)
    }
    ensures value {
        let first = Side.Lanes low.0 low.1 in
        MakesLanes out.old out.new made result
          (λ world regs. ShowAll world regs first (Side.Lanes high.0 high.1) first)
          λ _ it. shuffled it.first it.second low.1.count wanted.now
    }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for each in 0..made.count {
        let bits = either(out, low, high, wanted[each as usize]);
        parts.push(lane_part(out, made, each, bits));
    }
    parts
}

fn either(out: &mut Builder, low: (Value, Lanes), high: (Value, Lanes), index: u32) -> Word
    requires {
        HasVector out.old low.0 low.1
        × HasVector out.old high.0 high.1
        × (index < low.1.count + high.1.count)
    }
    ensures value {
        let first = Side.Lanes low.0 low.1 in
        YieldsWord out.old out.new result
          (λ world regs. ShowAll world regs first (Side.Lanes high.0 high.1) first)
          λ _ it. shuffled it.first it.second low.1.count [ index ] 0
    }
    ensures exists { Makes out.old out.new result }
{
    if index < low.1.count {
        lane(out, low.0, low.1, index)
    } else {
        lane(out, high.0, high.1, index - low.1.count)
    }
}

pub(super) fn swizzle<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    block: Option<u32>,
    table: Operand,
    indices: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by table)
        × Knows pass.old (named_by indices)
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.vector local (Mir.swizzle (option_of block) (operand_of table) (operand_of indices)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let (Some(made), Some(from), Some(by)) = (
        target_lanes(pass, local),
        vector_in(pass, table),
        vector_in(pass, indices),
    ) else {
        return decline(pass);
    };
    if by.1.count != made.count || !fits_block(block, from.1.count, made.count) {
        return decline(pass);
    }
    let parts = picked(&mut pass.out, block, from, by, made);
    set_parts(pass, local, &parts);
}

fn picked(
    out: &mut Builder,
    block: Option<u32>,
    from: (Value, Lanes),
    by: (Value, Lanes),
    made: Lanes,
) -> Vec<Part>
    requires {
        HasVector out.old from.0 from.1
        × HasVector out.old by.0 by.1
        × (by.1.count ≡ made.count)
        × FitsBlock block from.1.count made.count
    }
    ensures value { Swizzles out.old out.new made result block from by }
    ensures exists { HasParts out.old out.new result }
{
    if is_of_bytes(block, from.1, by.1, made) {
        each_word(
            out,
            Way::Lookup(block, from.0, from.1, Side::Lanes(by.0, by.1)),
            made,
        )
    } else {
        swizzled(out, block, from, by, made)
    }
}

fn fits_block(block: Option<u32>, in_table: u32, count: u32) -> bool
    ensures { result ≡ true → FitsBlock block in_table count }
{
    match block {
        Some(size) => size > 0 && in_table == count && count % size == 0,
        None => true,
    }
}

/// Where the lane's entries start in the table, and how many there are.
fn block_of(block: Option<u32>, in_table: u32, count: u32, lane: u32) -> (u32, u32)
    requires { FitsBlock block in_table count × (lane < count) }
    ensures inside { result.0 + result.1 ≤ in_table }
    ensures value {
        (table indices : Bits)
        → swizzled block in_table table indices lane ≡ chosen table result.0 result.1 (indices lane)
    }
{
    match block {
        Some(size) => (lane / size * size, size),
        None => (0, in_table),
    }
}

fn swizzled(
    out: &mut Builder,
    block: Option<u32>,
    from: (Value, Lanes),
    by: (Value, Lanes),
    made: Lanes,
) -> Vec<Part>
    requires {
        HasVector out.old from.0 from.1
        × HasVector out.old by.0 by.1
        × (by.1.count ≡ made.count)
        × FitsBlock block from.1.count made.count
    }
    ensures value {
        let table = Side.Lanes from.0 from.1 in
        MakesLanes out.old out.new made result
          (λ world regs. ShowAll world regs table (Side.Lanes by.0 by.1) table)
          λ _ it. swizzled block from.1.count it.first it.second
    }
    ensures exists { HasParts out.old out.new result }
{
    let mut parts = Vec::new();
    for each in 0..made.count {
        let index = lane(out, by.0, by.1, each);
        let (first, size) = block_of(block, from.1.count, made.count, each);
        let bits = chosen(out, from.0, from.1, first, size, index);
        parts.push(lane_part(out, made, each, bits));
    }
    parts
}
