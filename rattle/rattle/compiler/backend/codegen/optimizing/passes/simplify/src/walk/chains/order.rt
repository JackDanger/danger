// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which operands of a chain go last. The others keep their order, so that few values wait in
//! registers.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::walk::chains::arrivals::{Arrivals, at};
use crate::walk::chains::costs::Link;
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_func::operand::{imm, reg};
use shallow::FixedStack;

const LEAVES: usize = 24;

const MAX_MOVED: usize = 4;

/// An operand that arrives sooner after the floor waits for nothing that a turn or a long block
/// computes, and the processor hides its chain.
const MIN_WAIT: u32 = 8;

/// What an order must gain if it costs an instruction.
const UNFOLDING: u32 = 2;

#[derive(Drop)]
struct Chain {
    link: Link,
    leaves: [Operand; LEAVES],
    nleaves: usize,
    links: [Reg; LEAVES],
    nlinks: usize,
    /// A link has two operands that fold, so one of them costs an instruction already.
    unfolds: bool,
    full: bool,
}

/// Whether the flag of the test may be a carry: a sum takes it, and it orders unsigned words.
fn is_carry(link: Link, test: Test) -> bool {
    match test {
        Test::Int {
            cond: Cond::Ult | Cond::Ule | Cond::Ugt | Cond::Uge,
            ..
        } => link.op == BinOp::Add,
        _ => false,
    }
}

/// Each link takes the place of one waiting operand and adds two.
const MAX_PENDING: usize = LEAVES + 1;

type Pending = FixedStack<Operand, MAX_PENDING>;

/// The right operand comes off first if it is a link.
fn push_sides(pending: &mut Pending, t: &Arrivals, lhs: Operand, rhs: Operand)
    requires { length pending.old < 24 }
    ensures { length pending.new ≡ length pending.old + 2 }
{
    let (first, second) = if t.is_inner(rhs) {
        (rhs, lhs)
    } else {
        (lhs, rhs)
    };
    pending.push(second);
    pending.push(first);
}

impl Chain {
    /// Lists the links and leaves under `lhs` and `rhs`, in the order in which the links take them.
    fn gather(&mut self, t: &Arrivals, f: &Func, lhs: Operand, rhs: Operand)
        requires { Good f.now × (self.old.nleaves ≡ 0) × (self.old.nlinks ≡ 1) }
        ensures { (self.new.nleaves ≤ 24) × (self.new.nlinks ≤ 24) }
    {
        let mut pending = Pending::new();
        push_sides(&mut pending, t, lhs, rhs);
        while let Some(operand) = pending.pop() {
            if self.nleaves == LEAVES || self.nlinks == LEAVES {
                self.full = true;
                return;
            }
            match t.sole_writer(f, operand) {
                Inst::Bin { dst, lhs, rhs, .. } if t.is_inner(operand) => {
                    self.links[self.nlinks] = dst;
                    self.nlinks += 1;
                    self.sides(t, f, lhs, rhs);
                    push_sides(&mut pending, t, lhs, rhs);
                }
                _ => {
                    self.leaves[self.nleaves] = operand;
                    self.nleaves += 1;
                }
            }
        }
    }

    /// Whether at least two leaves are flags of tests, other than carries. In their own order each
    /// is joined as it is made, and in another they wait in registers, which costs more than a late
    /// leaf saves.
    fn takes_flags(&self, t: &Arrivals, f: &Func) -> bool
        requires { Good f.now }
    {
        let mut flags = 0u32;
        for k in 0..self.nleaves {
            if let Inst::Set { test, .. } = t.sole_writer(f, self.leaves[k % LEAVES]) {
                flags = flags.saturating_add(!is_carry(self.link, test) as u32);
            }
        }
        flags >= 2
    }

    fn sides(&mut self, t: &Arrivals, f: &Func, lhs: Operand, rhs: Operand)
        requires { Good f.now }
        ensures { (self.new.nleaves ≡ self.old.nleaves) × (self.new.nlinks ≡ self.old.nlinks) }
    {
        self.unfolds = self.unfolds || t.both_fold(f, self.link, lhs, rhs);
    }

    /// Moves the operand that arrives last of the first `end` behind the others.
    fn move_latest(&mut self, t: &Arrivals, f: &Func, end: usize)
        requires { Good f.now × (0 < end) × (end ≤ 24) }
        ensures { (self.new.nleaves ≡ self.old.nleaves) × (self.new.nlinks ≡ self.old.nlinks) }
    {
        let mut latest = 0;
        for k in 1..end {
            if t.arrival(f, self.link, self.leaves[k])
                >= t.arrival(f, self.link, self.leaves[latest])
            {
                latest = k;
            }
        }
        let leaf = self.leaves[latest];
        for k in latest..end - 1 {
            self.leaves[k] = self.leaves[k + 1];
        }
        self.leaves[end - 1] = leaf;
    }

    fn time(&self, t: &Arrivals, f: &Func) -> u32
        requires { Good f.now × (self.now.nleaves ≤ 24) }
    {
        let (a, b) = (self.leaves[0], self.leaves[1]);
        let mut time = t.time_of_pair(f, self.link, a, b);
        for k in 2..self.nleaves {
            time = t.time_after(f, self.link, time, self.leaves[k]);
        }
        if t.both_fold(f, self.link, a, b) && !self.unfolds {
            time = time.saturating_add(UNFOLDING);
        }
        time
    }

    fn mark(&self, t: &mut Arrivals, f: &Func, moved: usize)
        requires {
            Good f.now
            × (moved ≤ self.now.nleaves)
            × (self.now.nleaves ≤ 24)
            × (self.now.nlinks ≤ 24)
        }
    {
        for k in self.nleaves - moved..self.nleaves {
            if let Operand::Reg { reg } = self.leaves[k] {
                t.late[at(reg)] = t.arrival(f, self.link, self.leaves[k]).saturating_add(1);
            }
        }
        for k in 0..self.nlinks {
            t.marked[at(self.links[k])] = true;
        }
        t.any = true;
    }
}

/// Marks the chain that ends in `last`, if another order ends sooner, and notes that time.
pub fn mark(t: &mut Arrivals, f: &Func, link: Link, last: Reg, lhs: Operand, rhs: Operand)
    requires { Good f.now }
{
    if t.is_inner(reg(last)) || (!t.is_inner(lhs) && !t.is_inner(rhs)) {
        return;
    }
    let mut chain = Chain {
        link,
        leaves: [imm(0); LEAVES],
        nleaves: 0,
        links: [last; LEAVES],
        nlinks: 1,
        unfolds: t.both_fold(f, link, lhs, rhs),
        full: false,
    };
    chain.gather(t, f, lhs, rhs);
    if chain.full || chain.nleaves <= 2 || chain.takes_flags(t, f) {
        return;
    }
    let mut best = t.time[at(last)];
    let mut best_moved = 0;
    for moved in 1..chain.nleaves.min(MAX_MOVED + 1) {
        let end = chain.nleaves - moved + 1;
        chain.move_latest(t, f, end);
        let time = chain.time(t, f);
        if time < best {
            best = time;
            best_moved = moved;
        }
    }
    let wait = t.time_of(chain.leaves[chain.nleaves - 1]);
    if best_moved > 0 && wait >= t.floor.saturating_add(MIN_WAIT) {
        chain.mark(t, f, best_moved);
        t.time[at(last)] = best;
    }
}
