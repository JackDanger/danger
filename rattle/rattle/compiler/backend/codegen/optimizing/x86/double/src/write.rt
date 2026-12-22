// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the function with its pairs joined.

mod vectors;

ghost { from Rattle.low_func.specs.Named use Names4 };
ghost { from Rattle.wide_low.specs.Grown use Grew, Sized };

use crate::reading::{depth_of, insts_of, reads_of, source_of, writes_of};
use crate::{
    How, JOINED, Joined, MAX_COPIES, NO_LOC, NO_NUMBER, Role, Tables, as_row, at_row, meet, put,
    read, walk_end,
};
use ids::{Label, Signatures};
use low_func::build;
use low_func::rename::Renaming;
use low_func::target::Machine;
use machine::Vreg;
use wide_low::Loc;
use wide_x64_low::{Func, Inst};
use x64::{Long, Op, Whole};
use x64_halves::{Fact, Seat};
use x64_machine::X64;

/// The order of `vpermq` by which the halves change places.
const SWAP_HALVES: u8 = 0x4E;

pub fn long(out: &mut Func, op: Long)
    requires { Sized out.old }
    ensures { Sized out.new × Grew out.old out.new }
{
    build::push_op(out, Op::Long { op });
    // The searches that follow and allocation count rows, and this empty one among them.
    if let Long::Vector {
        by: Whole::Packed { .. },
        ..
    } = op
    {
        build::push(out, Inst::Nop);
    }
}

/// The row with its registers renamed. A move of vector registers reads by `names` and writes by
/// `all`; an operation does both by `all`.
fn push_renamed(out: &mut Func, inst: Inst, names: &Renaming, all: &Renaming)
    requires { Sized out.old × Names4 names.now × Names4 all.now }
    ensures { Sized out.new × Grew out.old out.new }
{
    match inst {
        Inst::Op { op } => build::push_op(out, X64::renamed(op, all)),
        Inst::Move {
            dst: Loc::Xmm { xmm: d },
            src: Loc::Xmm { xmm: s },
        } => {
            let dst = Loc::Xmm { xmm: all.vector(d) };
            build::push(
                out,
                Inst::Move {
                    dst,
                    src: Loc::Xmm {
                        xmm: names.vector(s),
                    },
                },
            );
        }
        Inst::Havoc {
            dst: Loc::Xmm { xmm },
        } => {
            build::push(
                out,
                Inst::Havoc {
                    dst: Loc::Xmm {
                        xmm: all.vector(xmm),
                    },
                },
            );
        }
        _ => build::push(out, inst),
    }
}

fn same_half(a: Option<u32>, b: Option<u32>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y,
        (None, None) => true,
        _ => false,
    }
}

impl Tables {
    /// Notes that the register is 0, and those that it comes from. False where there is no room.
    pub fn note_zeros(&mut self, f: &Func, x: Vreg) -> bool {
        let mut at = x;
        for step in 0..MAX_COPIES + 1 {
            // The check follows a register of one block by the lines that write it.
            let is_local = read(&self.check.seats.local, at.n as usize, false);
            if !is_local && read(&self.check.seats.numbers, at.n as usize, NO_NUMBER) == NO_NUMBER {
                if !self.has_room(f) {
                    return false;
                }
                put(
                    &mut self.check.seats.numbers,
                    at.n as usize,
                    self.check.seats.nfacts as u16,
                );
                put(
                    &mut self.check.seats.facts,
                    self.check.seats.nfacts,
                    Fact::Zero { of: at },
                );
                self.check.seats.nfacts += 1;
            }
            if step == MAX_COPIES {
                return true;
            }
            match source_of(at_row(f, read(&self.last, at.n as usize, 0) as usize)) {
                Some(src) => at = src,
                None => return true,
            }
        }
        true
    }

    /// A register whose low half is `x`.
    fn half(&mut self, out: &mut Func, x: Vreg) -> Vreg
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let Seat::High { low } = read(&self.check.seats.of, x.n as usize, Seat::New) else {
            return x;
        };
        if let Some(known) = self.joined_of(x.n, None) {
            return known;
        }
        let dst = build::fresh_xmm(out);
        self.note_joined(x.n, None, dst);
        long(
            out,
            Long::Extract {
                dst,
                src: Vreg { n: low },
            },
        );
        dst
    }

    /// A register whose halves are `x` and `y`.
    pub fn both(&mut self, out: &mut Func, x: Vreg, y: Vreg) -> Vreg
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        if self.are_halves(x, y) {
            return x;
        }
        if x.n == y.n && read(&self.twice, x.n as usize, 0) != 0 {
            return Vreg {
                n: read(&self.twice, x.n as usize, 0),
            };
        }
        if let Some(known) = self.joined_of(x.n, Some(y.n)) {
            // What was read last goes last.
            self.note_joined(x.n, Some(y.n), known);
            return known;
        }
        let both = self.join_halves(out, x, y);
        self.note_joined(x.n, Some(y.n), both);
        both
    }

    fn joined_of(&self, low: u32, high: Option<u32>) -> Option<Vreg> {
        for k in 0..JOINED {
            if let Some(known) = self.joined[k] {
                if known.low == low && same_half(known.high, high) {
                    return Some(known.both);
                }
            }
        }
        None
    }

    fn note_joined(&mut self, low: u32, high: Option<u32>, both: Vreg) {
        self.joined[self.next_joined % JOINED] = Some(Joined { low, high, both });
        self.next_joined = self.next_joined.saturating_add(1) % JOINED;
    }

    fn forget_joined(&mut self, sigs: &Signatures, inst: &Inst) {
        if let Some(x) = self.written(sigs, inst) {
            for k in 0..JOINED {
                if let Some(known) = self.joined[k] {
                    if known.low == x.n || same_half(known.high, Some(x.n)) {
                        self.joined[k] = None;
                    }
                }
            }
        }
    }

    /// A new register whose halves are `x` and `y`.
    fn join_halves(&mut self, out: &mut Func, x: Vreg, y: Vreg) -> Vreg
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        if self.are_halves(y, x) {
            let (dst, src, order) = (build::fresh_xmm(out), y, SWAP_HALVES);
            long(out, Long::Vpermq { dst, src, order });
            return dst;
        }
        let first = self.half(out, x);
        let src = self.half(out, y);
        let dst = build::fresh_xmm(out);
        long(
            out,
            Long::Insert {
                dst,
                first,
                src,
                high: true,
            },
        );
        dst
    }

    /// The register that a row which stays alone reads for `x`.
    fn source(&mut self, f: &Func, out: &mut Func, x: Vreg) -> Vreg
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let row = read(&self.last, x.n as usize, 0) as usize;
        if let Role::Lent = read(&self.roles, row, Role::Single) {
            if let Inst::Op {
                op: Op::Long {
                    op: Long::Insert {
                        dst,
                        first,
                        src,
                        ..
                    },
                },
            } = at_row(f, row)
            {
                if dst.n == x.n {
                    return self.both(out, first, src);
                }
            }
        }
        self.half(out, x)
    }

    pub fn join(&mut self, f: &Func, out: &mut Func, one: Inst, other: Inst, how: How)
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        match one {
            Inst::Op { op } => {
                if let Inst::Op { op: op2 } = other {
                    self.join_ops(f, out, op, op2, how);
                }
            }
            Inst::Move {
                dst,
                src: Loc::Xmm { xmm },
            } => {
                if let Inst::Move {
                    src: Loc::Xmm { xmm: xmm2 },
                    ..
                } = other
                {
                    let xmm = self.both(out, xmm, xmm2);
                    build::push(
                        out,
                        Inst::Move {
                            dst,
                            src: Loc::Xmm { xmm },
                        },
                    );
                }
            }
            _ => build::push(out, one),
        }
    }

    /// Whether nothing reads what the other half holds now. A walk that ends early answers false,
    /// which is safe: the result then goes through a new register.
    fn is_free(
        &mut self,
        f: &Func,
        sigs: &Signatures,
        other: u32,
        from: usize,
        end: usize,
    ) -> bool {
        self.b.len = 0;
        self.b.vector(Vreg { n: other });
        let stop = walk_end(from, end);
        for k in from..stop {
            // A row that waits reads where its partner stands.
            if let Role::Second { first, .. } = read(&self.roles, k, Role::Single) {
                reads_of(sigs, &at_row(f, first as usize), &mut self.a);
                if meet(&self.a, &self.b) {
                    return false;
                }
            }
            reads_of(sigs, &at_row(f, k), &mut self.a);
            if meet(&self.a, &self.b) {
                return false;
            }
            writes_of(sigs, &at_row(f, k), &mut self.a);
            if meet(&self.a, &self.b) {
                return true;
            }
        }
        stop == end && read(&self.check.seats.local, other as usize, false)
    }

    /// A new register for the result of the row at `row`, which writes `x`, where it cannot go
    /// straight to `x`.
    fn through(
        &mut self,
        f: &Func,
        sigs: &Signatures,
        out: &mut Func,
        x: Vreg,
        row: usize,
        end: usize,
    ) -> Option<Vreg>
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let direct = match read(&self.check.seats.of, x.n as usize, Seat::New) {
            Seat::Alone => true,
            Seat::Low { high } => self.is_free(f, sigs, high, row.saturating_add(1), end),
            _ => false,
        };
        if direct {
            None
        } else {
            Some(build::fresh_xmm(out))
        }
    }

    /// Brings each listed source to a register's low half, and says which in `names`. Where the row
    /// writes through a new register, a source that it also writes is copied there first.
    fn read_halves(
        &mut self,
        f: &Func,
        out: &mut Func,
        names: &mut Renaming,
        written: Option<Vreg>,
        through: Option<Vreg>,
    )
        requires { Sized out.old × Names4 names.old }
        ensures { Sized out.new × Names4 names.new × Grew out.old out.new }
    {
        for k in 0..self.a.len {
            if let Loc::Xmm { xmm } = read(&self.a.locs, k, NO_LOC) {
                let src = Loc::Xmm {
                    xmm: match self.twin_for(xmm, written) {
                        Some(twin) => twin,
                        None => self.source(f, out, xmm),
                    },
                };
                names.add(Loc::Xmm { xmm }, src);
                if let Some(x) = written {
                    if let Some(t) = through {
                        if x.n == xmm.n {
                            build::push(
                                out,
                                Inst::Move {
                                    dst: Loc::Xmm { xmm: t },
                                    src,
                                },
                            );
                        }
                    }
                }
            }
        }
    }

    pub fn alone(&mut self, f: &Func, sigs: &Signatures, out: &mut Func, row: usize, end: usize)
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let inst = at_row(f, row);
        let mut names = Renaming::new();
        let written = self.written(sigs, &inst);
        let through = match written {
            Some(x) => self.through(f, sigs, out, x, row, end),
            None => None,
        };
        reads_of(sigs, &inst, &mut self.a);
        self.read_halves(f, out, &mut names, written, through);
        let mut all = Renaming::new();
        if let Some(x) = written {
            if let Some(t) = through {
                all.add(Loc::Xmm { xmm: x }, Loc::Xmm { xmm: t });
            }
        }
        for k in 0..self.a.len {
            if let Loc::Xmm { xmm } = read(&self.a.locs, k, NO_LOC) {
                all.add(
                    Loc::Xmm { xmm },
                    Loc::Xmm {
                        xmm: names.vector(xmm),
                    },
                );
            }
        }
        push_renamed(out, inst, &names, &all);
        let Some(x) = written else {
            return;
        };
        if let Some(src) = through {
            let free = self.low_is_free(f, sigs, x, row, end);
            self.seat_through(out, x, src, free);
        }
        let above = if row > 0 {
            at_row(f, row - 1)
        } else {
            Inst::Nop
        };
        self.copy_twice(sigs, out, inst, above, x, &all);
    }

    /// Whether `x` is a high half and nothing reads what its low half holds now.
    fn low_is_free(
        &mut self,
        f: &Func,
        sigs: &Signatures,
        x: Vreg,
        row: usize,
        end: usize,
    ) -> bool {
        match read(&self.check.seats.of, x.n as usize, Seat::New) {
            Seat::High { low } => self.is_free(f, sigs, low, row.saturating_add(1), end),
            _ => false,
        }
    }

    /// The result that went through `src` takes its place in the seat of `x`. Where `free`, the
    /// other half need not keep what it holds.
    fn seat_through(&self, out: &mut Func, x: Vreg, src: Vreg, free: bool)
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        match read(&self.check.seats.of, x.n as usize, Seat::New) {
            Seat::High { low } => {
                let dst = Vreg { n: low };
                if free {
                    build::push(
                        out,
                        Inst::Havoc {
                            dst: Loc::Xmm { xmm: dst },
                        },
                    );
                }
                long(
                    out,
                    Long::Insert {
                        dst,
                        first: dst,
                        src,
                        high: true,
                    },
                );
            }
            _ => long(
                out,
                Long::Insert {
                    dst: x,
                    first: x,
                    src,
                    high: false,
                },
            ),
        }
    }

    /// Writes in `out` the function with its pairs joined.
    pub fn rewrite(&mut self, f: &Func, sigs: &Signatures, out: &mut Func)
        requires { Sized f.now × Sized out.old }
        ensures { Sized out.new }
    {
        build::clear::<X64>(out, f.id, f.nblocks);
        out.nxmms = f.nxmms;
        self.check.seats.nfacts = 0;
        self.note_twice(f, sigs, out);
        for b in 0..f.nblocks {
            let insts = insts_of(f, b);
            let label = Label { id: as_row(b) };
            let first = insts.first as usize;
            let end = first + insts.len as usize;
            build::start(out, label);
            self.joined = [None; JOINED];
            for row in first..end {
                match read(&self.roles, row, Role::Single) {
                    Role::Single => {
                        if !self.is_spent(f, row) {
                            self.alone(f, sigs, out, row, end);
                        }
                    }
                    Role::First { .. } | Role::Lent => {}
                    Role::Second {
                        first,
                        how: How::Swapped,
                    } => {
                        let other = at_row(f, first as usize);
                        self.join(f, out, at_row(f, row), other, How::Same);
                    }
                    Role::Second { first, how } => {
                        let one = at_row(f, first as usize);
                        self.join(f, out, one, at_row(f, row), how);
                    }
                }
                if let Role::Second { first, .. } = read(&self.roles, row, Role::Single) {
                    self.forget_joined(sigs, &at_row(f, first as usize));
                }
                if let Role::First { .. } = read(&self.roles, row, Role::Single) {
                    continue;
                }
                self.forget_joined(sigs, &at_row(f, row));
            }
            build::end(out, label, f.blocks[b].term, depth_of(f, b));
        }
    }
}
