// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How long each item is and where each label stands. It is a search: writing checks every length
//! and distance.
//!
//! Every jump starts near. A jump whose distance fits a byte is made short, which only brings
//! places closer together.

ghost { from Rattle.x64_asm.specs.Fine use Fine };
ghost { from Rattle.x64_asm.specs.TheConstants use LABELS };
ghost { from Rattle.x64_assemble.specs.View use is_placed };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use FitsSigned as SFits, w8 };

use ids::Label;
use x64_asm::{Code, ITEMS, Item, LABELS};

#[derive(Clone, Copy)]
pub struct ItemSize {
    pub len: u8,
    pub short: bool,
}

#[derive(Drop)]
pub struct Places {
    pub sizes: [ItemSize; ITEMS],
    /// From the function's start. A label that stands nowhere has a stale row. Layout checks that
    /// no item names one.
    pub labels: [u32; LABELS],
    /// Of the function in hand: how many labels it has, and the length of its bytes.
    pub nlabels: usize,
    pub len: u32,
}

const SHORT: ItemSize = ItemSize {
    len: 2,
    short: true,
};

const MAX_ROUNDS: u32 = 3;

impl Places {
    /// Whether the label is one of the function's, within its bytes.
    pub fn is_placed(&self, label: Label) -> bool
        requires { self.now.nlabels ≤ LABELS }
        ensures { result ≡ is_placed self.now label.id }
    {
        (label.id as usize) < self.nlabels && self.labels[label.id as usize] <= self.len
    }

    /// Whether a jump from `start` to `end` would reach the label if it were short.
    fn reaches(&self, start: u32, end: u32, to: Label) -> bool
        requires { (to.id < LABELS) × (start < 2 ^ 31) }
    {
        let target = self.labels[to.id as usize] as i64;
        if target >= end as i64 {
            is_short(target - end as i64)
        } else {
            is_short(target - (start as i64 + 2))
        }
    }
}

pub fn is_short(distance: i64) -> bool
    ensures { T result → SFits w8 distance }
{
    -128 <= distance && distance <= 127
}

const LEA_LEN: usize = 7;

fn near_len(item: &Item) -> usize
    ensures { result ≤ 15 }
{
    match item {
        Item::Inst { inst } => match x64_encode::try_len(inst) {
            Some(len) => len,
            None => 0,
        },
        Item::Here { .. } => 0,
        Item::Jmp { .. } | Item::Call { .. } | Item::Tail { .. } => 5,
        Item::Jcc { .. } => 6,
        Item::AddrOf { .. } | Item::Address { .. } => LEA_LEN,
        Item::Entry { .. } | Item::CallVia { .. } => 4,
    }
}

fn measure(code: &Code, p: &mut Places)
    requires { Fine code.now }
    ensures { p.new.nlabels ≡ code.now.nlabels }
{
    p.nlabels = code.nlabels;
    for k in 0..code.nitems {
        p.sizes[k] = ItemSize {
            len: near_len(&code.items[k]) as u8,
            short: false,
        };
    }
}

/// Sets each label, and the length of the whole, from the sizes.
fn place(code: &Code, p: &mut Places)
    requires { Fine code.now }
    ensures { p.new.nlabels ≡ p.old.nlabels }
{
    let mut at = 0;
    for k in 0..code.nitems {
        if let Item::Here { label } = code.items[k] {
            p.labels[label.id as usize] = at;
        }
        at += p.sizes[k].len as u32;
    }
    p.len = at;
}

/// Answers whether any jump became short. Distances are judged on the places as they were.
fn shrink(code: &Code, p: &mut Places) -> bool
    requires { Fine code.now }
    ensures { p.new.nlabels ≡ p.old.nlabels }
{
    let mut changed = false;
    let mut at = 0;
    for k in 0..code.nitems {
        let size = p.sizes[k];
        let end = at + size.len as u32;
        let shorter = match code.items[k] {
            Item::Jmp { to } | Item::Jcc { to, .. } => !size.short && p.reaches(at, end, to),
            _ => false,
        };
        if shorter {
            p.sizes[k] = SHORT;
            changed = true;
        }
        at = end;
    }
    changed
}

pub fn search(code: &Code, p: &mut Places)
    requires { Fine code.now }
    ensures { p.new.nlabels ≡ code.now.nlabels }
{
    measure(code, p);
    place(code, p);
    let mut round = 0;
    while round < MAX_ROUNDS && shrink(code, p) {
        place(code, p);
        round += 1;
    }
}
