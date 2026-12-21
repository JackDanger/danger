// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Registers that hold a word twice, so that a read of both halves needs no copy.

ghost { from Rattle.low_func.specs.Named use Names4 };
ghost { from Rattle.wide_low.specs.Grown use Grew, Sized };

use crate::names::LOW_TWICE;
use crate::reading::reads_of;
use crate::walk::alone::is_zeroing;
use crate::write::long;
use crate::{How, NO_LOC, Role, Tables, at_row, put, read};
use ids::Signatures;
use low_func::build;
use low_func::rename::Renaming;
use machine::{Vreg, Width};
use wide_low::Loc;
use wide_x64_low::{Func, Inst};
use x64::{Lane, Long, Op, Whole, Xm};
use x64_halves::Fact;

/// The lowest word, four times.
const ALL_LOWEST: u8 = 0;

fn low_func_lane(all: &Renaming, src: Lane) -> Lane
    requires { Names4 all.now }
{
    match src {
        Lane::Xmm { xmm } => Lane::Xmm {
            xmm: all.vector(xmm),
        },
        _ => src,
    }
}

/// The width of the lane that the operation repeats, the register that it writes and its source.
fn repeated(op: Op) -> Option<(Width, Vreg, Vreg)> {
    match op {
        Op::Pshufd { dst, src, order } if order == LOW_TWICE => Some((Width::W64, dst, src)),
        Op::Pshufd { dst, src, order } if order == ALL_LOWEST => Some((Width::W32, dst, src)),
        Op::Vector {
            by: Whole::Spread { w },
            dst,
            src: Xm::Xmm { xmm },
            ..
        } if w == Width::W8 || w == Width::W16 => Some((w, dst, xmm)),
        _ => None,
    }
}

fn zero_both(out: &mut Func, by: Whole, dst: Vreg)
    requires { Sized out.old }
    ensures { Sized out.new × Grew out.old out.new }
{
    let unset = Loc::Xmm { xmm: dst };
    build::push(out, Inst::Havoc { dst: unset });
    let (first, src) = (dst, Xm::Xmm { xmm: dst });
    long(
        out,
        Long::Vector {
            by,
            dst,
            first,
            src,
        },
    );
}

impl Tables {
    /// Refreshes the register that holds `x` twice, after a write to `x`.
    pub fn copy_twice(
        &mut self,
        sigs: &Signatures,
        out: &mut Func,
        inst: Inst,
        above: Inst,
        x: Vreg,
        all: &Renaming,
    )
        requires { Sized out.old × Names4 all.now }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let twin = read(&self.twice, x.n as usize, 0);
        if twin == 0 {
            return;
        }
        let dst = Vreg { n: twin };
        let made = match inst {
            Inst::Move {
                src: Loc::Xmm { xmm },
                ..
            } => match self.written(sigs, &above) {
                Some(made) if made.n == xmm.n => above,
                _ => inst,
            },
            _ => inst,
        };
        if let Inst::Op { op } = made {
            if let Op::Long {
                op: Long::Broadcast { w, src, .. },
            } = op
            {
                let src = low_func_lane(all, src);
                return long(out, Long::Broadcast { w, dst, src });
            }
            if let Op::Vector {
                by,
                first,
                src: Xm::Xmm { xmm },
                ..
            } = op
                && is_zeroing(by, first, xmm)
            {
                return zero_both(out, by, dst);
            }
            if let Some((w, _, src)) = repeated(op) {
                if src.n != x.n && !self.is_high(src) {
                    let src = Lane::Xmm {
                        xmm: all.vector(src),
                    };
                    return long(out, Long::Broadcast { w, dst, src });
                }
            }
        }
        long(
            out,
            Long::Insert {
                dst,
                first: x,
                src: x,
                high: true,
            },
        );
    }

    /// Whether the one row that writes `x` repeats a lane, so that a broadcast takes its place.
    /// Outside loops it counts only where no load there may join, since a wider one may wait for a
    /// caller's narrower stores.
    pub fn is_spread(&self, f: &Func, x: Vreg) -> bool {
        let in_loop = read(&self.depths, x.n as usize, 0) > 0;
        if read(&self.defs, x.n as usize, 0) != 1 || !(in_loop || self.takes_all) {
            return false;
        }
        let row = read(&self.last, x.n as usize, 0) as usize;
        let (made, to) = match at_row(f, row) {
            Inst::Move {
                src: Loc::Xmm { xmm },
                ..
            } if row > 0 => (at_row(f, row - 1), xmm),
            inst => (inst, x),
        };
        match made {
            Inst::Op {
                op: Op::Long {
                    op: Long::Broadcast { dst, .. },
                },
            } => dst.n == to.n,
            Inst::Op { op } => match repeated(op) {
                Some((_, dst, src)) => dst.n == to.n && src.n != x.n && !self.is_high(src),
                None => false,
            },
            _ => false,
        }
    }

    /// The register that holds a word of one block twice, for a row that only reads the word. The
    /// word's own register may then go unread.
    pub fn twin_for(&self, x: Vreg, written: Option<Vreg>) -> Option<Vreg> {
        let twin = read(&self.twice, x.n as usize, 0);
        let is_written = matches!(written, Some(to) if to.n == x.n);
        let is_local = read(&self.check.seats.local, x.n as usize, false);
        if twin != 0 && is_local && !is_written {
            Some(Vreg { n: twin })
        } else {
            None
        }
    }

    fn want_twice(&mut self, f: &Func, out: &mut Func, x: Vreg, y: Vreg)
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        if x.n != y.n || !self.is_alone(x) || read(&self.twice, x.n as usize, 0) != 0 {
            return;
        }
        // The check follows a register of one block by the lines that write it.
        if read(&self.check.seats.local, x.n as usize, false) {
            let both = build::fresh_xmm(out);
            put(&mut self.twice, x.n as usize, both.n);
        } else if self.has_room(f) {
            let both = build::fresh_xmm(out);
            put(&mut self.twice, x.n as usize, both.n);
            put(
                &mut self.check.seats.facts,
                self.check.seats.nfacts,
                Fact::Twice { of: x, both },
            );
            self.check.seats.nfacts += 1;
        }
    }

    pub fn note_twice(&mut self, f: &Func, sigs: &Signatures, out: &mut Func)
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        for j in 0..f.ninsts {
            if let Role::Lent = read(&self.roles, j, Role::Single) {
                if let Inst::Op {
                    op: Op::Long {
                        op: Long::Insert { first, src, .. },
                    },
                } = at_row(f, j)
                {
                    self.want_twice(f, out, first, src);
                }
            }
            if let Role::Second {
                first,
                how: How::Same | How::Swapped,
            } = read(&self.roles, j, Role::Single)
            {
                reads_of(sigs, &at_row(f, first as usize), &mut self.a);
                reads_of(sigs, &at_row(f, j), &mut self.b);
                for k in 0..self.a.len {
                    if let Loc::Xmm { xmm } = read(&self.a.locs, k, NO_LOC) {
                        if let Loc::Xmm { xmm: other } = read(&self.b.locs, k, NO_LOC) {
                            self.want_twice(f, out, xmm, other);
                        }
                    }
                }
            }
        }
    }
}
