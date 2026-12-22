// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An order of the window's lines in which each pack stands together.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::sink::packs::check::are_apart;
use crate::sink::packs::{LANES, NONE, PACKS, WINDOW};
use mid::{Func, Inst};
use mid_func::regs::Regs;

const WORDS: usize = WINDOW / 64;

type Set = [u64; WORDS];

#[derive(Drop)]
pub struct Tables {
    /// The earlier lines that each line waits for.
    pub waits: [Set; WINDOW],
    pub done: Set,
    pub order: [u16; WINDOW],
    pub len: usize,
}

fn has(set: &Set, at: usize) -> bool {
    set[at / 64 % WORDS] >> (at % 64) & 1 == 1
}

impl Tables {
    pub fn placed(&self, k: usize) -> u16 {
        self.order[k % WINDOW]
    }

    fn is_ready(&self, at: usize) -> bool {
        for w in 0..WORDS {
            if self.waits[at % WINDOW][w] & !self.done[w] != 0 {
                return false;
            }
        }
        true
    }

    /// The first line with no place yet that the line waits for, or the line itself.
    fn awaited(&self, at: usize) -> usize {
        for w in 0..WORDS {
            let left = self.waits[at % WINDOW][w] & !self.done[w];
            if left != 0 {
                return 64 * w + left.trailing_zeros() as usize;
            }
        }
        at
    }

    /// The first line from `from` on that has no place yet, or `len`.
    fn first_left(&self, from: usize, len: usize) -> usize {
        for at in from..len {
            if !has(&self.done, at) {
                return at;
            }
        }
        len
    }

    fn place(&mut self, at: usize) {
        self.order[self.len % WINDOW] = (at % WINDOW) as u16;
        self.len = self.len.saturating_add(1);
        self.done[at / 64 % WORDS] |= 1 << (at % 64);
    }
}

impl crate::sink::packs::Tables {
    /// Places the line with its pack, if they wait for nothing.
    fn place_if_ready(&mut self, at: usize) -> bool {
        let id = self.pack_of[at % WINDOW];
        if id == NONE {
            let ready = self.order.is_ready(at);
            if ready {
                self.order.place(at);
            }
            return ready;
        }
        let pack = self.packs[id as usize % PACKS];
        for k in 0..LANES {
            if k < pack.len as usize && !self.order.is_ready(pack.lines[k] as usize) {
                return false;
            }
        }
        for k in 0..LANES {
            if k < pack.len as usize {
                self.order.place(pack.lines[k] as usize);
            }
        }
        true
    }

    /// A line with no place yet that the line or its pack waits for, or the line itself.
    fn awaited(&self, at: usize) -> usize {
        let id = self.pack_of[at % WINDOW];
        if id == NONE {
            return self.order.awaited(at);
        }
        let pack = self.packs[id as usize % PACKS];
        for k in 0..LANES {
            let line = pack.lines[k] as usize;
            if k < pack.len as usize && !self.order.is_ready(line) {
                return self.order.awaited(line);
            }
        }
        at
    }

    /// Places the line, or one that it waits for. Other lines stay back, so that few words wait in
    /// registers.
    fn place_next(&mut self, from: usize) -> bool {
        let mut at = from;
        for counter in 0..self.len {
            if self.place_if_ready(at) {
                return true;
            }
            at = self.awaited(at);
        }
        false
    }

    /// Where the moves start that end the window. They stay there, since they may write phi
    /// registers.
    pub fn last_moves(&self, f: &Func) -> usize {
        let mut first = 0;
        for at in 0..self.len {
            if !matches!(self.line(f, at), Inst::Move { .. } | Inst::Nop) {
                first = at.saturating_add(1);
            }
        }
        first
    }

    /// Returns whether there is such an order.
    pub fn arrange(&mut self, f: &Func) -> bool
        requires { Good f.now }
    {
        let mut list = Regs::new();
        let tail = self.last_moves(f);
        for at in 0..self.len {
            let inst = self.line(f, at);
            let mut waits = [0; WORDS];
            for earlier in 0..at {
                if at >= tail || !are_apart(f, &self.line(f, earlier), &inst, &mut list) {
                    waits[earlier / 64 % WORDS] |= 1 << (earlier % 64);
                }
            }
            self.order.waits[at % WINDOW] = waits;
        }
        self.order.done = [0; WORDS];
        self.order.len = 0;
        let mut from = 0;
        for counter in 0..self.len {
            from = self.order.first_left(from, self.len);
            if from < self.len && !self.place_next(from) {
                return false;
            }
        }
        true
    }
}
