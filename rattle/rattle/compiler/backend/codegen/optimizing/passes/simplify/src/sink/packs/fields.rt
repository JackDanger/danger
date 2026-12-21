// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields of one item, which `vector` loads and stores field by field, come side by side.

ghost { from Rattle.simplify.specs.TheConstants use sink-packs-LANES as LANES };

use crate::sink::packs::{LANES, NONE, Tables, WINDOW};
use ids::Class;
use machine::Width;
use mid::{Addr, Func, INSTS, Inst, Operand, REGS};
use mid_func::lanes;
use mid_func::operand::{reg, same, same_start};

/// A load or a store of a word of a vector register.
#[derive(Clone, Copy)]
struct Access {
    addr: Addr,
    stores: bool,
}

fn access(f: &Func, inst: Inst) -> Option<Access> {
    let (addr, word, stores) = match inst {
        Inst::Load {
            w: Width::W64,
            dst,
            addr,
        } => (addr, dst, false),
        Inst::Store {
            w: Width::W64,
            addr,
            src: Operand::Reg { reg },
        } => (addr, reg, true),
        _ => return None,
    };
    let is_float = f.classes[word.id as usize % REGS] == Class::Float;
    is_float.then_some(Access { addr, stores })
}

/// How far the second access lies past the first, if they are of one kind and one array.
fn past(f: &Func, first: Inst, second: Inst) -> Option<i64> {
    let (a, b) = (access(f, first)?, access(f, second)?);
    let is_along = a.stores == b.stores && same_start(a.addr, b.addr);
    is_along.then_some(b.addr.disp as i64 - a.addr.disp as i64)
}

fn skips(f: &Func, first: Inst, second: Inst) -> bool {
    matches!(past(f, first, second), Some(by) if by > 8)
}

/// Whether the second line does what the first does, and not to its result.
fn goes_on(first: Inst, second: Inst) -> bool {
    match (first, second) {
        (
            Inst::Lanes { op, w, dst, .. },
            Inst::Lanes {
                op: other,
                w: x,
                lhs,
                rhs,
                ..
            },
        ) => lanes::same(op, other) && w == x && !same(lhs, reg(dst)) && !same(rhs, reg(dst)),
        _ => false,
    }
}

/// Whether three lines in a row take one field of three items.
pub fn has_fields(f: &Func) -> bool {
    for row in 2..f.ninsts.min(INSTS) {
        if skips(f, f.insts[row - 2], f.insts[row - 1])
            && skips(f, f.insts[row - 1], f.insts[row])
        {
            return true;
        }
    }
    false
}

impl Tables {
    /// Whether the line stands among those that take one field of each item.
    pub fn is_spaced(&self, f: &Func, at: usize) -> bool {
        let inst = self.line(f, at);
        let next = at.saturating_add(1);
        let after = next < self.len && skips(f, inst, self.line(f, next));
        after || (at > 0 && skips(f, self.line(f, at - 1), inst))
    }

    /// The same, of a line in no pack.
    fn is_field(&self, f: &Func, at: usize) -> bool {
        self.pack_of[at % WINDOW] == NONE && self.is_spaced(f, at)
    }

    /// The later line that takes the word above or below.
    fn neighbor(&self, f: &Func, at: usize) -> Option<usize> {
        for other in at.saturating_add(1)..self.len {
            let by = past(f, self.line(f, at), self.line(f, other));
            if (by == Some(8) || by == Some(-8)) && self.is_field(f, other) {
                return Some(other);
            }
        }
        None
    }

    /// Adds a pack for each two fields that lie side by side, and returns whether there are any.
    pub fn find_fields(&mut self, f: &Func) -> bool {
        let first = self.npacks;
        for at in 0..self.len.min(WINDOW) {
            if !self.is_field(f, at) {
                continue;
            }
            if let Some(other) = self.neighbor(f, at) {
                let rises = past(f, self.line(f, at), self.line(f, other)) == Some(8);
                let (low, high) = if rises { (at, other) } else { (other, at) };
                let mut lines = [NONE; LANES];
                lines[0] = (low % WINDOW) as u16;
                lines[1] = (high % WINDOW) as u16;
                self.add_pack(lines, 2);
            }
        }
        let any = self.npacks > first;
        if any {
            self.keep_runs(f);
        }
        any
    }

    /// Packs the like lines on lanes that stand side by side, so that a store takes none of them
    /// away from the others.
    fn keep_runs(&mut self, f: &Func) {
        let (mut lines, mut len) = ([NONE; LANES], 0);
        for at in 0..self.len.min(WINDOW) {
            let inst = self.line(f, at);
            if let Inst::Nop = inst {
                continue;
            }
            let is_free = self.pack_of[at] == NONE && matches!(inst, Inst::Lanes { .. });
            if !is_free || len == LANES || !self.goes_on(f, lines, len, inst) {
                self.keep_run(lines, len);
                (lines, len) = ([NONE; LANES], 0);
            }
            if is_free {
                lines[len] = at as u16;
                len += 1;
            }
        }
        self.keep_run(lines, len);
    }

    /// Whether the line goes on from each of the run's.
    fn goes_on(&self, f: &Func, lines: [u16; LANES], len: usize, inst: Inst) -> bool
        requires { len ≤ LANES }
    {
        for k in 0..len {
            if !goes_on(self.line(f, lines[k] as usize), inst) {
                return false;
            }
        }
        true
    }

    fn keep_run(&mut self, lines: [u16; LANES], len: usize)
        requires { len ≤ LANES }
    {
        if len >= 2 {
            self.add_pack(lines, len as u8);
        }
    }
}
