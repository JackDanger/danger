// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads a word at once, where a run loads its bytes apart and puts them together.

ghost { from Rattle.flat.specs.Deciding use Betters, IsReady };
ghost {
  from Rattle.flat.specs.Passes.Merging use
    ArePlain, IsPiece, IsWhole, MovesUp, by_operands, piece_of
};
ghost {
  from Rattle.flat.specs.Recalling use
    AreAimed, HasFound, HasMarked, IsJoin, IsTop, MayMerge, MayStandFor, StillHolds, flag_in
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use op_at };
ghost { from Rattle.flat_ir.types use Kind, Op };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Logic use ◌⊎◌ };

use super::{aim, before, is_same, spares_memory};
use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;
use limits::{MAX_MERGED_STEPS, MAX_PLAIN_ROUNDS};

/// An offset between these would change its sign inside a word.
const LAST_OFFSET: u32 = 0x7fff_fff8;

const FIRST_NEGATIVE: u32 = 0x8000_0000;

#[derive(Drop)]
pub struct Merger {
    tops: Table<u32>,
    /// The only jump to each label.
    jumps: Table<u32>,
    /// These are plain: they point into no hidden object, whose bytes may be unknown.
    values: Table<bool>,
    variables: Table<bool>,
    /// Whether no hidden object ever holds a pointer to one, so that every load is plain.
    is_clean: bool,
}

impl Merger {
    pub fn new() -> Merger {
        Merger {
            tops: Table::new(),
            jumps: Table::new(),
            values: Table::new(),
            variables: Table::new(),
            is_clean: false,
        }
    }

    pub fn run<level l>(&mut self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { IsReady b.old }
        ensures { Betters b.old b.new }
    {
        list_tops(&mut self.tops, b);
        if self.tops.is_empty() {
            return;
        }
        let Some(is_clean) = find_plain(&mut self.values, &mut self.variables, b) else {
            return;
        };
        self.is_clean = is_clean;
        aim_all(&mut self.jumps, b);
        self.merge_all(b);
    }

    /// A piece may itself be put together, so the first goes first.
    fn merge_all<level l>(&self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { IsReady b.old × HasFound self.now b.old }
        ensures { Betters b.old b.new }
    {
        let mut next = 0;
        while next < self.tops.len() {
            self.merge(b, self.tops.item(next));
            next += 1;
        }
    }

    fn merge(&self, b: &mut Builder, top: u32)
        requires { IsReady b.old × HasFound self.now b.old }
        ensures merges { MayMerge b.old b.new }
        ensures found { HasFound self.now b.new }
    {
        if top >= b.position() {
            return;
        }
        let Some(whole) = merged(b, &self.jumps, top) else {
            return;
        };
        if !self.values.item_if_any(whole.a, false) {
            return;
        }
        b.ops.put(top, whole);
    }
}

fn list_tops(tops: &mut Table<u32>, b: &Builder) {
    tops.clear();
    if !joins_loads(b) {
        return;
    }
    for position in 0..b.position() {
        if may_join(&b.op(position)) {
            tops.push(position);
        }
    }
}

/// Most functions have nothing to list, and this finds it out sooner.
fn joins_loads(b: &Builder) -> bool {
    for op in b.ops.as_slice() {
        if may_join(op) && reads_a_load(b, op) {
            return true;
        }
    }
    false
}

#[inline(always)]
fn may_join(op: &Op) -> bool {
    match op.kind {
        Kind::Insert => op.d == 0,
        Kind::Alu => op.x == OR,
        _ => false,
    }
}

#[cold]
fn reads_a_load(b: &Builder, op: &Op) -> bool {
    let is_load = |at| matches!(b.ops.item_if_any(at, NOTHING).kind, Kind::Load);
    is_load(op.a) || is_load(op.b)
}

fn aim_all(jumps: &mut Table<u32>, b: &Builder)
    requires { IsReady b.now }
    ensures { AreAimed (program_of b.now) jumps.new (length b.now.ops) }
{
    jumps.fill(b.targets.len(), NONE);
    for position in 0..b.position() {
        aim(jumps, b.op(position), position);
    }
}

/// It first takes it that no hidden object holds a pointer to one, and says whether that was kept.
fn find_plain(values: &mut Table<bool>, variables: &mut Table<bool>, b: &Builder) -> Option<bool>
    ensures {
        IfSome result λ is_clean.
          ArePlain (program_of b.now) is_clean (flag_in values.new) (flag_in variables.new)
    }
{
    if settles(values, variables, b, true) {
        Some(true)
    } else if settles(values, variables, b, false) {
        Some(false)
    } else {
        None
    }
}

/// A variable counts as plain until a round finds otherwise. It fails if the last round does.
fn settles(
    values: &mut Table<bool>,
    variables: &mut Table<bool>,
    b: &Builder,
    is_clean: bool,
) -> bool
    ensures {
        IsTrue result
        → ArePlain (program_of b.now) is_clean (flag_in values.new) (flag_in variables.new)
    }
{
    variables.fill(b.variables.len(), true);
    'rounds: for _ in 0..MAX_PLAIN_ROUNDS {
        let Some(are_kept) = mark_all(values, variables, b, is_clean) else {
            return false;
        };
        if are_kept {
            return true;
        }
    }
    false
}

/// Says whether the variables are as they were. It fails at a store that isn't as it takes them to be.
fn mark_all(
    values: &mut Table<bool>,
    variables: &mut Table<bool>,
    b: &Builder,
    is_clean: bool,
) -> Option<bool>
    ensures {
        IfSome result λ are_kept.
          IsTrue are_kept
          → ArePlain (program_of b.now) is_clean (flag_in values.new) (flag_in variables.new)
    }
{
    let mut are_kept = true;
    values.clear();
    for position in 0..b.position() {
        let op = b.op(position);
        let is_kept = mark(values, variables, op, is_clean);
        if !is_kept && matches!(op.kind, Kind::Store) {
            return None;
        }
        are_kept &= is_kept;
    }
    Some(are_kept)
}

#[inline(always)]
fn mark(values: &mut Table<bool>, variables: &mut Table<bool>, op: Op, is_clean: bool) -> bool
    ensures { HasMarked is_clean values.old values.new variables.old variables.new op result }
{
    let (first, second, third) = (
        values.item_if_any(op.a, false),
        values.item_if_any(op.b, false),
        values.item_if_any(op.c, false),
    );
    let variable = variables.item_if_any(op.c, false);
    values.push(may_be_plain(op.kind, first, second, variable, is_clean));
    if is_lost(op.kind, first, variable) {
        variables.put(op.c, false);
        return false;
    }
    !may_hide(op.kind, first, third, is_clean)
}

/// Whether it sets a plain variable to what may not be plain.
#[inline(always)]
fn is_lost(kind: Kind, first: bool, variable: bool) -> bool
    ensures if_so { IsTrue result → variable ≡ true }
    ensures if_not { result ≡ false → kind ≡ Kind.Set → variable ≡ true → first ≡ true }
{
    matches!(kind, Kind::Set) && variable && !first
}

/// Whether it may put such a pointer where there should be none.
#[inline(always)]
fn may_hide(kind: Kind, address: bool, stored: bool, is_clean: bool) -> bool
    ensures {
        result ≡ false → kind ≡ Kind.Store → is_clean ≡ true → (address ≡ true) ⊎ (stored ≡ true)
    }
{
    matches!(kind, Kind::Store) && is_clean && !address && !stored
}

#[inline(always)]
fn may_be_plain(kind: Kind, first: bool, second: bool, variable: bool, is_clean: bool) -> bool
    ensures { result ≡ by_operands kind first second variable is_clean }
{
    match kind {
        Kind::Constant | Kind::Incoming | Kind::Symbol | Kind::Multiply | Kind::Compare => true,
        Kind::Load => first || is_clean,
        Kind::Address | Kind::Alu | Kind::Shift | Kind::Extend => first,
        Kind::Insert | Kind::Select => first && second,
        Kind::Get => variable,
        _ => false,
    }
}

/// A piece goes above the low bytes.
#[derive(Clone, Copy)]
struct Join {
    low: Value,
    piece: Value,
    start: u8,
    width: u8,
}

fn merged(b: &Builder, jumps: &Table<u32>, top: u32) -> Option<Op>
    requires { IsTop b.now jumps.now top }
    ensures { IfSome result (MayStandFor (program_of b.now) top) }
{
    let last = join_at(b, top)?;
    let whole = whole_of(last, b.op(last.piece), b.op(top).class)?;
    let (mut at, mut below) = (top, whole.width);
    'chain: for _ in 0..8 {
        let Some(join) = join_at(b, at) else {
            if is_piece(b, jumps, whole, at, 0, below, top) {
                return Some(whole);
            }
            return None;
        };
        if !adds_piece(b, jumps, whole, join, below, top) {
            return None;
        }
        (at, below) = (join.low, join.start);
    }
    None
}

fn join_at(b: &Builder, at: u32) -> Option<Join>
    requires { IsReady b.now × (at < length b.now.ops) }
    ensures { IfSome result (IsJoin b.now at) }
{
    let op = b.op(at);
    if keeps_the_rest(op) {
        return Some(Join {
            low: op.a,
            piece: op.b,
            start: op.x,
            width: op.width,
        });
    } else if !is_or(op) {
        return None;
    }
    if let Some(join) = moved_up(b, op.a, op.b, op.width) {
        return Some(join);
    }
    let join = moved_up(b, op.b, op.a, op.width)?;
    Some(join)
}

#[inline(always)]
fn keeps_the_rest(op: Op) -> bool
    ensures { IsTrue result → (op.kind ≡ Kind.Insert) × (op.d ≡ 0) }
{
    matches!(op.kind, Kind::Insert) && op.d == 0
}

#[inline(always)]
fn is_or(op: Op) -> bool
    ensures { IsTrue result → (op.kind ≡ Kind.Alu) × (op.x ≡ 1) }
{
    matches!(op.kind, Kind::Alu) && op.x == OR
}

#[inline(always)]
fn moves_bytes_up(op: Op) -> bool
    ensures { IsTrue result → MovesUp op op.a (op.d / 8) }
{
    matches!(op.kind, Kind::Shift) && op.x == SHL && op.b == ANY && op.d % 8 == 0
}

/// All of the piece has to stay within both widths.
fn moved_up(b: &Builder, low: Value, high: Value, width: u8) -> Option<Join>
    requires { IsReady b.now × (high < length b.now.ops) }
    ensures {
        IfSome result λ it.
          (it.low ≡ low)
          × (it.piece < length b.now.ops)
          × MovesUp (op_at (program_of b.now) high) it.piece it.start
          × (it.start + it.width ≤ (op_at (program_of b.now) high).width)
          × (it.start + it.width ≤ width)
    }
{
    let shift = b.op(high);
    if !moves_bytes_up(shift) {
        return None;
    }
    let (bytes, piece) = (shift.d / 8, b.op(shift.a));
    let end = bytes + piece.width as u32;
    if end > shift.width as u32 || end > width as u32 {
        return None;
    }
    Some(Join {
        low,
        piece: shift.a,
        start: bytes as u8,
        width: piece.width,
    })
}

/// The load that ends where the last piece does.
fn whole_of(join: Join, last: Op, class: u8) -> Option<Op>
    ensures { IfSome result λ it. IsWhole it × (it.class ≡ class) }
{
    let (width, d) = (
        join.start.wrapping_add(join.width),
        last.d.wrapping_sub(join.start as u32),
    );
    if !matches!(last.kind, Kind::Load)
        || last.c != 0
        || !matches!(width, 2 | 4 | 8)
        || (LAST_OFFSET < d && d < FIRST_NEGATIVE)
    {
        return None;
    }
    Some(Op {
        width,
        class,
        d,
        ..last
    })
}

fn adds_piece(b: &Builder, jumps: &Table<u32>, whole: Op, it: Join, end: u8, top: u32) -> bool
    requires { IsTop b.now jumps.now top × (it.piece < length b.now.ops) × (end ≤ 8) }
    ensures {
        IsTrue result
        → (it.start + it.width ≡ end)
          × IsPiece (program_of b.now) whole top it.piece it.start it.width
    }
{
    it.start as u32 + it.width as u32 == end as u32
        && is_piece(b, jumps, whole, it.piece, it.start, it.width, top)
}

fn is_piece(
    b: &Builder,
    jumps: &Table<u32>,
    whole: Op,
    at: u32,
    start: u8,
    width: u8,
    top: u32,
) -> bool
    requires { IsTop b.now jumps.now top × (at < length b.now.ops) × (start + width ≤ 8) }
    ensures { IsTrue result → IsPiece (program_of b.now) whole top at start width }
{
    let op = b.op(at);
    if op.class > 8 || !is_same(op, piece_of(whole, start, width, op.class)) {
        return false;
    }
    still_holds(b, jumps, at, top)
}

#[inline(always)]
fn piece_of(whole: Op, start: u8, width: u8, class: u8) -> Op
    ensures { result ≡ piece_of whole start width class }
{
    Op {
        width,
        class,
        d: whole.d.wrapping_add(start as u32),
        ..whole
    }
}

/// Whether the load is on the only way to the top, and nothing after it changes memory.
fn still_holds(b: &Builder, jumps: &Table<u32>, load: u32, top: u32) -> bool
    requires { IsTop b.now jumps.now top }
    ensures { IsTrue result → StillHolds (program_of b.now) load top }
{
    let mut at = top;
    'way: for _ in 0..MAX_MERGED_STEPS {
        if at <= load {
            return false;
        }
        let Some(from) = before(b, jumps, at) else {
            return false;
        };
        if from == load {
            return true;
        } else if !spares_memory(b.op(from).kind) {
            return false;
        }
        at = from;
    }
    false
}
