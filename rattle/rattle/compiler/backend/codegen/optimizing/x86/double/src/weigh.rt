// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of the pairs gain.

use crate::find::is_slow;
use crate::kinds::Kind;
use crate::reading::{depth_of, insts_of, reads_of, writes_of};
use crate::row_kinds::is_on_words;
use crate::{How, NO_LOC, REGS, Role, Tables, at_row, put, read};
use ids::Signatures;
use wide_low::Loc;
use wide_x64_low::{Func, Inst};
use x64::{Long, Op, Xm};
use x64_halves::Seat;

/// What an instruction fewer gains.
const SAVED: i64 = 2;

/// What a move between halves costs: one port takes those.
const ACROSS: i64 = 4;

/// What a division or a root fewer gains.
const SAVED_SLOW: i64 = 10;

fn saved_by(op: Op) -> i64 {
    match op {
        Op::Vector { by, .. } if is_slow(by) => SAVED_SLOW,
        _ => SAVED,
    }
}

fn moves_cost(moves: i64) -> i64 {
    ACROSS.saturating_mul(moves)
}

/// How often a row at that loop depth is taken to run.
pub fn weight(depth: u8) -> i64 {
    if depth > 4 {
        4096
    } else {
        1 << (3 * depth as u32)
    }
}

impl Tables {
    /// Whether the row brings down a high word for an extension that now takes it where it is.
    pub fn is_spent(&self, f: &Func, row: usize) -> bool {
        let Inst::Op {
            op: Op::Pshufd { dst, .. },
        } = at_row(f, row)
        else {
            return false;
        };
        let next = row.saturating_add(2);
        let Role::Second {
            how: How::Extend,
            ..
        } = read(&self.roles, next, Role::Single)
        else {
            return false;
        };
        match at_row(f, next) {
            Inst::Op {
                op: Op::Vector {
                    src: Xm::Xmm { xmm },
                    ..
                },
            } => xmm.n == dst.n,
            _ => false,
        }
    }

    fn gain(&mut self, root: u32, by: i64) {
        let had = read(&self.gains, root as usize, 0);
        put(&mut self.gains, root as usize, had.saturating_add(by));
    }

    /// The root of the tree of `x`, or of its low half. The walk points each register that it stops
    /// at two steps up, so that a long chain of ties soon gets short.
    fn root(&mut self, x: u32) -> u32 {
        let mut at = match read(&self.check.seats.of, x as usize, Seat::New) {
            Seat::High { low } => low,
            _ => x,
        };
        for counter in 0..REGS {
            let parent = read(&self.parents, at as usize, 0);
            if parent == at {
                return at;
            }
            let next = read(&self.parents, parent as usize, 0);
            put(&mut self.parents, at as usize, next);
            at = next;
        }
        at
    }

    /// Ties the listed vector registers to `to`, or to the first of them, and returns that.
    fn tie_listed(&mut self, to: u32) -> u32 {
        let mut first = to;
        for k in 0..self.a.len {
            if let Loc::Xmm { xmm } = read(&self.a.locs, k, NO_LOC) {
                let root = self.root(xmm.n);
                if first == 0 {
                    first = root;
                } else if !self.is_alone(xmm) {
                    let top = self.root(first);
                    put(&mut self.parents, root as usize, top);
                }
            }
        }
        first
    }

    fn tie(&mut self, sigs: &Signatures, one: &Inst, other: &Inst) -> u32 {
        writes_of(sigs, one, &mut self.a);
        let first = self.tie_listed(0);
        reads_of(sigs, one, &mut self.a);
        let first = self.tie_listed(first);
        reads_of(sigs, other, &mut self.a);
        self.tie_listed(first)
    }

    /// Charges a move between halves for each listed high half.
    fn charge_listed(&mut self, times: i64) {
        for k in 0..self.a.len {
            if let Loc::Xmm { xmm } = read(&self.a.locs, k, NO_LOC) {
                let root = self.root(xmm.n);
                self.gain(
                    root,
                    times.saturating_mul(-ACROSS * self.is_high(xmm) as i64),
                );
            }
        }
    }

    /// Charges each move between halves that the row needs where it stays alone.
    fn charge_alone(&mut self, sigs: &Signatures, inst: &Inst, times: i64) {
        if is_on_words(inst) {
            return;
        }
        reads_of(sigs, inst, &mut self.a);
        self.charge_listed(times);
        writes_of(sigs, inst, &mut self.a);
        self.charge_listed(times);
    }

    /// The moves between halves that bring the sources of two rows side by side.
    fn joins(&mut self, sigs: &Signatures, one: &Inst, other: &Inst) -> i64 {
        reads_of(sigs, one, &mut self.a);
        reads_of(sigs, other, &mut self.b);
        let mut moves: i64 = 0;
        for k in 0..self.a.len {
            if let Loc::Xmm { xmm: x } = read(&self.a.locs, k, NO_LOC) {
                if let Loc::Xmm { xmm: y } = read(&self.b.locs, k, NO_LOC) {
                    if self.are_halves(y, x) {
                        moves = moves.saturating_add(1);
                    } else if !self.are_halves(x, y) && !(x.n == y.n && self.is_alone(x)) {
                        let halves = self.is_high(x) as i64 + self.is_high(y) as i64;
                        moves = moves.saturating_add(1 + halves);
                    }
                }
            }
        }
        moves
    }

    /// Charges the copy of a source of both rows to both halves, once, where it is written.
    fn charge_twice(&mut self, f: &Func, sigs: &Signatures, one: &Inst, other: &Inst, root: u32) {
        reads_of(sigs, one, &mut self.a);
        reads_of(sigs, other, &mut self.b);
        for k in 0..self.a.len {
            if let Loc::Xmm { xmm: x } = read(&self.a.locs, k, NO_LOC) {
                if let Loc::Xmm { xmm: y } = read(&self.b.locs, k, NO_LOC) {
                    let charged = read(&self.charged, x.n as usize, false);
                    if x.n == y.n
                        && self.is_alone(x)
                        && !charged
                        && !self.is_spread(f, x)
                        && !self.is_zero(f, x)
                    {
                        put(&mut self.charged, x.n as usize, true);
                        let cost = weight(read(&self.depths, x.n as usize, 0));
                        self.gain(root, 0i64.saturating_sub(moves_cost(cost)));
                    }
                }
            }
        }
    }

    fn gain_of(
        &mut self,
        f: &Func,
        sigs: &Signatures,
        first: usize,
        second: usize,
        how: How,
    ) -> i64 {
        let Inst::Op { op } = at_row(f, first) else {
            return 0i64.saturating_sub(moves_cost(self.joins(
                sigs,
                &at_row(f, first),
                &at_row(f, second),
            )));
        };
        match how {
            How::Same | How::Swapped => saved_by(op).saturating_sub(moves_cost(self.joins(
                sigs,
                &at_row(f, first),
                &at_row(f, second),
            ))),
            How::Cross => SAVED - ACROSS,
            How::Extend => match op {
                Op::Vector {
                    src: Xm::Xmm { xmm },
                    ..
                } => 2 * SAVED - ACROSS * self.is_high(xmm) as i64,
                _ => 0,
            },
            How::Zip => match op {
                Op::Vector {
                    first: a,
                    src: Xm::Xmm { xmm },
                    ..
                } if self.is_zero(f, xmm) => SAVED - ACROSS * self.is_high(a) as i64,
                _ => SAVED - 2 * ACROSS,
            },
        }
    }

    /// Credits an insert that lends halves which the pairing keeps in one register.
    fn credit_lent(&mut self, f: &Func, row: usize, times: i64) {
        if let Inst::Op {
            op: Op::Long {
                op: Long::Insert { first, src, .. },
            },
        } = at_row(f, row)
        {
            if self.are_halves(first, src) {
                let root = self.root(first.n);
                self.gain(root, times.saturating_mul(ACROSS));
            }
        }
    }

    /// A load that must stay single is not charged for the half that it fills.
    fn weigh(&mut self, f: &Func, sigs: &Signatures) {
        for r in 0..f.nxmms {
            put(&mut self.parents, r as usize, r);
            put(&mut self.gains, r as usize, 0);
            put(&mut self.charged, r as usize, false);
        }
        for j in 0..f.ninsts {
            if let Role::Second { first, .. } = read(&self.roles, j, Role::Single) {
                self.tie(sigs, &at_row(f, first as usize), &at_row(f, j));
            }
        }
        for b in 0..f.nblocks {
            let insts = insts_of(f, b);
            let times = weight(depth_of(f, b));
            for i in insts.first as usize..insts.first as usize + insts.len as usize {
                match read(&self.roles, i, Role::Single) {
                    Role::Single => {
                        if !self.is_spent(f, i) && read(&self.kinds, i, Kind::Other) != Kind::Half {
                            self.charge_alone(sigs, &at_row(f, i), times);
                        }
                    }
                    Role::First { .. } => {}
                    Role::Lent => self.credit_lent(f, i, times),
                    Role::Second { first, how } => {
                        let root = self.tie(sigs, &at_row(f, first as usize), &at_row(f, i));
                        let gain = match how {
                            How::Swapped => self.gain_of(f, sigs, i, first as usize, how),
                            _ => self.gain_of(f, sigs, first as usize, i, how),
                        };
                        let root = self.root(root);
                        self.gain(root, times.saturating_mul(gain));
                        if let How::Same | How::Swapped = how {
                            self.charge_twice(
                                f,
                                sigs,
                                &at_row(f, first as usize),
                                &at_row(f, i),
                                root,
                            );
                        }
                    }
                }
            }
        }
    }

    /// Parts what gains nothing.
    pub fn prune(&mut self, f: &Func, sigs: &Signatures) {
        self.weigh(f, sigs);
        for j in 0..f.ninsts {
            if let Role::Second { first, .. } = read(&self.roles, j, Role::Single) {
                let tied = self.tie(sigs, &at_row(f, first as usize), &at_row(f, j));
                let root = self.root(tied);
                if read(&self.gains, root as usize, 0) <= 0 {
                    put(&mut self.roles, j, Role::Single);
                    put(&mut self.roles, first as usize, Role::Single);
                }
            }
        }
        for r in 0..f.nxmms {
            if let Seat::Low { high } = read(&self.check.seats.of, r as usize, Seat::New) {
                let root = self.root(r);
                if read(&self.gains, root as usize, 0) <= 0 {
                    put(&mut self.check.seats.of, r as usize, Seat::Alone);
                    put(&mut self.check.seats.of, high as usize, Seat::Alone);
                }
            }
        }
    }
}
