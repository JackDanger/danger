// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cuts a function's items where the stack pointer may move, and where control does.

ghost {
  from Rattle.o3_emit.specs.Pieces use
    AreBelow, AreCut, AreHomes, AreLinked, AreWhole, EndBy, IsPartial, end_of
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use length as vec_len };

use crate::plan::{Need, need, raises_rsp};
use crate::shift::{can_shift, names_rsp};
use ids::Label;
use low_func::regs::Locs;
use o3_graph::Graph;
use x64::Inst;
use x64_asm::Item;

/// How a piece leads to the next.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum End {
    Falls,
    /// It is a label, or it ends with a call. The stack pointer may move after it.
    Moves,
    Stops,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Jump {
    None,
    Direct,
    /// It takes the address of a table, by which the next piece jumps.
    Table,
    Row,
}

/// A label, or a run of items that ends at a label, a jump or a call.
#[derive(Clone, Copy)]
pub struct Piece {
    pub first: u32,
    pub items: u32,
    /// Its block's rank in the order of blocks.
    pub rank: u32,
    pub end: End,
    pub jump: Jump,
    /// The piece that it jumps to.
    pub to: u32,
    /// How many of `ALL` runs jump, or go by this row.
    pub share: u32,
    pub call: Need,
    pub leaves: bool,
    /// It names no part of the frame on its way to a trap.
    pub only_traps: bool,
}

impl Piece {
    pub fn jumps(&self) -> bool {
        !matches!(self.jump, Jump::None)
    }

    pub fn calls(&self) -> bool {
        matches!(self.call, Need::Function | Need::Routine)
    }

    fn of<'a>(&self, items: &'a [Item]) -> &'a [Item]
        requires { end_of self.now ≤ length items.now }
    {
        &items[self.first as usize..self.first as usize + self.items as usize]
    }

    pub fn needs_frame(&self, items: &[Item], top: u32, named: &mut Locs) -> bool
        requires { top < 2 ^ 31 × end_of self.now ≤ length items.now }
    {
        for item in self.of(items) {
            if let Item::Inst {
                inst: Inst::Op { op, .. },
            } = *item
            {
                if !raises_rsp(op) && !can_shift(op, top, named) {
                    return true;
                }
            }
        }
        false
    }
}

pub const ALL: u32 = 1024;

#[derive(Drop)]
pub struct Cut {
    pub pieces: Vec<Piece>,
    /// Each label's piece.
    pub homes: Vec<u32>,
}

impl Cut {
    fn add(&mut self, piece: Piece)
        requires { IsPartial self.old × piece.to < vec_len self.old.homes }
        ensures partial {
            IsPartial self.new × AreBelow (vec_len self.new.pieces) self.new.homes
        }
        ensures rows { self.new.pieces ≡ self.old.pieces ++ [ piece ] }
        ensures homes { self.new.homes ≡ self.old.homes }
        ensures lengths {
            (vec_len self.new.pieces ≡ vec_len self.old.pieces + 1)
            × (vec_len self.new.homes ≡ vec_len self.old.homes)
        }
    {
        self.pieces.push(piece);
    }

    /// The label's piece is the next one.
    fn settle(&mut self, label: Label)
        requires {
            IsPartial self.old
            × label.id < vec_len self.old.homes
            × vec_len self.old.pieces < 2 ^ 32
        }
        ensures partial { IsPartial self.new }
        ensures rows { self.new.pieces ≡ self.old.pieces }
        ensures lengths {
            (vec_len self.new.pieces ≡ vec_len self.old.pieces)
            × (vec_len self.new.homes ≡ vec_len self.old.homes)
        }
    {
        self.homes[label.id as usize] = self.pieces.len() as u32;
    }
}

fn start(first: u32, rank: u32) -> Piece
    ensures { (result.to ≡ 0) × (end_of result ≡ first) }
{
    Piece {
        first,
        items: 0,
        rank,
        end: End::Falls,
        jump: Jump::None,
        to: 0,
        share: 0,
        call: Need::Nothing,
        leaves: false,
        only_traps: false,
    }
}

/// A label that is no block's takes the rank of the code around it.
fn rank_of(ranks: &[u32], label: u32, around: u32) -> u32 {
    match ranks.get(label as usize) {
        Some(rank) => *rank,
        None => around,
    }
}

/// The rank of the code that follows a branch.
fn rank_after(items: &[Item], index: usize, ranks: &[u32], around: u32) -> u32
    requires { index < length items.now }
{
    match items.get(index + 1) {
        Some(Item::Here { label: to } | Item::Jmp { to }) => rank_of(ranks, to.id, around),
        _ => around,
    }
}

/// How often a branch goes to the block of the first rank. Ranks go up by two for a block that isn't
/// rare and for each loop, and by one for a likely block.
fn share(rank: u32, other: u32) -> u32 {
    let (depth, other_depth) = (rank.saturating_sub(1) / 2, other.saturating_sub(1) / 2);
    if rank == other {
        ALL / 2
    } else if rank == 0 {
        0
    } else if other == 0 {
        ALL
    } else if depth != other_depth {
        if rank > other { ALL - ALL / 8 } else { ALL / 8 }
    } else if rank > other {
        ALL - ALL / 5
    } else {
        ALL / 5
    }
}

fn is_row(items: &[Item], index: usize) -> bool {
    matches!(items.get(index), Some(Item::Entry { .. }))
}

/// The rows of a table from this item on.
fn rows_from(items: &[Item], first: usize) -> u32
    requires { length items.now < 2 ^ 30 }
{
    let mut rows = 0;
    for index in first..items.len() {
        if !is_row(items, index) {
            break;
        }
        rows += 1;
    }
    rows
}

fn names_frame(items: &[Item], named: &mut Locs) -> bool {
    for item in items {
        if let Item::Inst {
            inst: Inst::Op { op, .. },
        } = *item
        {
            if names_rsp(op, named) {
                return true;
            }
        }
    }
    false
}

/// The piece that is being cut, whose `to` is still a label.
#[derive(Clone, Copy)]
pub struct Open {
    pub piece: Piece,
    follows_label: bool,
    /// How many rows the last table has.
    rows: u32,
    ends: bool,
    next_rank: u32,
}

fn label(open: Open, index: u32, rank: u32, rows: u32) -> Open
    ensures { end_of result.piece ≡ index }
{
    let mut piece = start(index, rank);
    if rows == 0 {
        piece.end = End::Moves;
    }
    Open {
        piece,
        rows,
        next_rank: rank,
        ..open
    }
}

fn jump(mut open: Open, jump: Jump, to: Label, share: u32, falls: bool) -> Open
    ensures { end_of result.piece ≡ end_of open.piece }
{
    open.piece.jump = jump;
    open.piece.to = to.id;
    open.piece.share = share;
    if !falls {
        open.piece.end = End::Stops;
    }
    open
}

fn call(mut open: Open, need: Need, items: &[Item], named: &mut Locs) -> Open
    requires { end_of open.piece ≤ length items.now }
    ensures { end_of result.piece ≡ end_of open.piece }
{
    open.piece.call = need;
    match need {
        Need::Nothing => open.ends = false,
        Need::Trap => {
            open.piece.end = End::Stops;
            open.piece.only_traps = open.follows_label && !names_frame(open.piece.of(items), named);
        }
        Need::Function | Need::Routine => open.piece.end = End::Moves,
    }
    open
}

fn stop(mut open: Open, leaves: bool) -> Open
    ensures { end_of result.piece ≡ end_of open.piece }
{
    open.piece.end = End::Stops;
    open.piece.leaves = leaves;
    open
}

fn take(
    graph: &Graph,
    items: &[Item],
    index: usize,
    ranks: &[u32],
    mut open: Open,
    named: &mut Locs,
) -> Open
    requires { length items.now < 2 ^ 30 × index < length items.now × (end_of open.piece ≡ index) }
    ensures { end_of result.piece ≡ index }
{
    let rank = open.piece.rank;
    open.ends = true;
    open.next_rank = rank;
    match items[index] {
        Item::Here { label: own } => {
            let rows = rows_from(items, index + 1);
            label(open, index as u32, rank_of(ranks, own.id, rank), rows)
        }
        Item::Jmp { to } => jump(open, Jump::Direct, to, ALL, false),
        Item::Jcc { to, .. } => {
            open.next_rank = rank_after(items, index, ranks, rank);
            let share = share(rank_of(ranks, to.id, rank), open.next_rank);
            jump(open, Jump::Direct, to, share, true)
        }
        Item::AddrOf { label: table, .. } => jump(open, Jump::Table, table, ALL, true),
        Item::Entry { to, .. } => {
            let share = ALL / open.rows.max(1);
            jump(open, Jump::Row, to, share, is_row(items, index + 1))
        }
        Item::Call { callee } | Item::CallVia { callee } => {
            call(open, need(graph, callee), items, named)
        }
        Item::Tail { .. } => stop(open, true),
        Item::Inst { inst } => match inst {
            Inst::Ret => stop(open, true),
            Inst::JmpTo { .. } | Inst::Ud2 => stop(open, false),
            _ => Open {
                ends: false,
                ..open
            },
        },
        Item::Address { .. } => Open {
            ends: false,
            ..open
        },
    }
}

/// What follows a piece that has ended. Past a jump, nothing comes but by a label.
fn after(open: Open, next: u32, is_label: bool) -> Open
    ensures { (result.piece.to ≡ 0) × (end_of result.piece ≡ next) }
{
    let mut piece = start(next, open.next_rank);
    if let End::Stops = open.piece.end {
        piece.end = End::Stops;
    }
    Open {
        piece,
        follows_label: is_label,
        ..open
    }
}

/// The first item, which makes the frame, is in no piece, and an empty piece comes last. It fails at
/// a label that is out of range.
fn cut_items(graph: &Graph, items: &[Item], ranks: &[u32], cut: &mut Cut) -> bool
    requires { 0 < length items.now × length items.now < 2 ^ 30 × AreCut cut.old }
    ensures { IsTrue result → AreWhole cut.new × EndBy (length items.now) cut.new.pieces }
{
    let mut named = Locs::new();
    let mut open = Open {
        piece: start(1, rank_of(ranks, 0, 0)),
        follows_label: false,
        rows: 0,
        ends: false,
        next_rank: 0,
    };
    for index in 1..items.len() {
        if let Item::Inst {
            inst: Inst::Op { .. },
        } = items[index]
        {
            open.piece.items += 1;
            continue;
        }

        let mut is_label = false;
        if let Item::Here { label } = items[index] {
            if label.id as usize >= cut.homes.len() {
                return false;
            }
            cut.add(open.piece);
            cut.settle(label);
            is_label = true;
        }

        open = take(graph, items, index, ranks, open, &mut named);
        if open.piece.to as usize >= cut.homes.len() {
            return false;
        }
        open.piece.items += 1;
        if open.ends || is_label {
            cut.add(open.piece);
            open = after(open, index as u32 + 1, is_label);
        }
    }
    open.piece.end = End::Stops;
    cut.add(open.piece);
    cut.add(after(open, items.len() as u32, false).piece);
    true
}

pub fn cut(graph: &Graph, items: &[Item], labels: usize, ranks: &[u32]) -> Option<Cut>
    requires { 0 < length items.now × length items.now < 2 ^ 30 }
    ensures {
        IfSome result
          λ it. AreLinked it.pieces × AreHomes it × EndBy (length items.now) it.pieces
    }
{
    let mut cut = Cut {
        pieces: Vec::with_capacity(3 * labels.min(items.len()) + 4),
        homes: vec![0; labels.max(1)],
    };
    if !cut_items(graph, items, ranks, &mut cut) {
        return None;
    }
    for index in 0..cut.pieces.len() {
        let label = cut.pieces[index].to;
        cut.pieces[index].to = cut.homes[label as usize];
    }
    Some(cut)
}
