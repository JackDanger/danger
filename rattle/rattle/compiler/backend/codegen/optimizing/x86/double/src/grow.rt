// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Widenings of several steps, as one instruction.

ghost { from Rattle.wide_low.specs.Grown use Sized };

use crate::reading::insts_of;
use crate::{Tables, at_row, put};
use ids::Signatures;
use machine::{Vreg, Width};
use wide_low::Loc;
use wide_x64_low::{Func, Inst};
use x64::{LaneOp, Long, Op, Whole, Xm};

/// How far up a block the search reads for what made a register.
const LOOK_BACK: usize = 32;

fn doubled(w: Width) -> Option<Width> {
    match w {
        Width::W8 => Some(Width::W16),
        Width::W16 => Some(Width::W32),
        Width::W32 => Some(Width::W64),
        Width::W64 => None,
    }
}

fn is_double(from: Width, to: Width) -> bool {
    match doubled(from) {
        Some(w) => w == to,
        None => false,
    }
}

/// A register, and the width of the lowest lanes that were widened.
#[derive(Clone, Copy)]
struct Grown {
    from: Width,
    src: Vreg,
}

impl Tables {
    /// The row that last wrote `x` above `row`, past copies.
    fn made_above(
        &mut self,
        sigs: &Signatures,
        out: &Func,
        first: usize,
        row: usize,
        x: Vreg,
    ) -> Option<usize> {
        let mut reg = x;
        for step in 1..LOOK_BACK {
            if row < first.saturating_add(step) {
                return None;
            }
            let at = row - step;
            let inst = at_row(out, at);
            if let Some(d) = self.written(sigs, &inst) {
                if d.n == reg.n {
                    match inst {
                        Inst::Move {
                            src: Loc::Xmm { xmm },
                            ..
                        } => reg = xmm,
                        _ => return Some(at),
                    }
                }
            }
        }
        None
    }

    /// How the row at `at` widens, to the lanes `w`.
    fn grown_at(
        &mut self,
        f: &Func,
        out: &Func,
        at: usize,
        w: Width,
        signed: bool,
    ) -> Option<Grown> {
        let Inst::Op { op } = at_row(out, at) else {
            return None;
        };
        match op {
            Op::Long {
                op: Long::Widen {
                    signed: s,
                    from,
                    src: Xm::Xmm { xmm },
                    ..
                },
            } if s == signed && is_double(from, w) => Some(Grown { from, src: xmm }),
            Op::Vector {
                by: Whole::Lanes {
                    op: LaneOp::UnpackLow,
                    w: from,
                },
                first,
                src: Xm::Xmm { xmm },
                ..
            } if !signed && is_double(from, w) && self.is_zero(f, xmm) && self.note_zeros(f, xmm) =>
                { Some(Grown { from, src: first }) }
            Op::Vector {
                by: Whole::Lanes {
                    op: LaneOp::Extend,
                    w: from,
                },
                src: Xm::Xmm { xmm },
                ..
            } if signed && is_double(from, w) => Some(Grown { from, src: xmm }),
            _ => None,
        }
    }

    fn grow_row(&mut self, f: &Func, sigs: &Signatures, out: &mut Func, first: usize, row: usize)
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        let Inst::Op {
            op: Op::Long {
                op: Long::Widen {
                    signed,
                    from,
                    dst,
                    src: Xm::Xmm { xmm: y },
                },
            },
        } = at_row(out, row)
        else {
            return;
        };
        let Some(to) = doubled(from) else {
            return;
        };
        let Some(at) = self.made_above(sigs, out, first, row, y) else {
            return;
        };
        let Some(grown) = self.grown_at(f, out, at, from, signed) else {
            return;
        };
        if !self.unwritten(sigs, out, at, row, grown.src) {
            return;
        }
        let op = Op::Long {
            op: Long::Grow {
                signed,
                from: grown.from,
                to,
                dst,
                src: grown.src,
            },
        };
        put(&mut out.insts, row, Inst::Op { op });
    }

    /// Whether no row after `from` and before `to` writes `x`.
    fn unwritten(&mut self, sigs: &Signatures, f: &Func, from: usize, to: usize, x: Vreg) -> bool {
        for at in from.saturating_add(1)..to {
            if let Some(d) = self.written(sigs, &at_row(f, at)) {
                if d.n == x.n {
                    return false;
                }
            }
        }
        true
    }

    /// Writes each widening of what a widening made as one row.
    pub fn grow_blocks(&mut self, f: &Func, sigs: &Signatures, out: &mut Func)
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        for b in 0..out.nblocks {
            let insts = insts_of(out, b);
            let first = insts.first as usize;
            for row in first..first + insts.len as usize {
                self.grow_row(f, sigs, out, first, row);
            }
        }
    }
}
