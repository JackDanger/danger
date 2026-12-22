// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one operation that stands for a pair of operations.

ghost { from Rattle.wide_low.specs.Grown use Grew, Sized };

use crate::write::long;
use crate::{How, Tables, read};
use low_func::build;
use machine::Vreg;
use wide_x64_low::Func;
use x64::{Long, Op, PackedOp, Whole, Xm};
use x64_halves::Seat;

// Orders of `vpermq`. From the lowest, each two bits name the word that a word of the result takes.

/// The low half's two words, each twice.
const SPREAD_LOW: u8 = 0x50;

/// The high half's two words, each twice.
const SPREAD_HIGH: u8 = 0xFA;

/// The two words in the middle change places.
const SWAP_MIDDLE: u8 = 0xD8;

impl Tables {
    /// The two words of `x`, each in the low word of a half.
    pub(super) fn spread(&self, out: &mut Func, x: Vreg) -> Vreg
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let dst = build::fresh_xmm(out);
        match read(&self.check.seats.of, x.n as usize, Seat::New) {
            Seat::High { low } => long(
                out,
                Long::Vpermq {
                    dst,
                    src: Vreg { n: low },
                    order: SPREAD_HIGH,
                },
            ),
            _ => long(
                out,
                Long::Vpermq {
                    dst,
                    src: x,
                    order: SPREAD_LOW,
                },
            ),
        }
        dst
    }

    fn join_vectors(&mut self, f: &Func, out: &mut Func, one: Op, other: Op, how: How)
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let Op::Vector {
            by,
            dst,
            first: a,
            src: Xm::Xmm { xmm: b },
        } = one
        else {
            return;
        };
        let Op::Vector {
            first: a2,
            src: Xm::Xmm { xmm: b2 },
            ..
        } = other
        else {
            return;
        };
        match how {
            How::Same | How::Swapped => {
                let first = self.both(out, a, a2);
                let xmm = self.both(out, b, b2);
                long(
                    out,
                    Long::Vector {
                        by,
                        dst,
                        first,
                        src: Xm::Xmm { xmm },
                    },
                );
            }
            How::Cross => {
                let mixed = build::fresh_xmm(out);
                long(
                    out,
                    Long::Vector {
                        by,
                        dst: mixed,
                        first: a,
                        src: Xm::Xmm { xmm: a2 },
                    },
                );
                long(
                    out,
                    Long::Vpermq {
                        dst,
                        src: mixed,
                        order: SWAP_MIDDLE,
                    },
                );
            }
            How::Extend => {
                let xmm = self.half(out, b);
                let src = Xm::Xmm { xmm };
                let widen = match by {
                    Whole::Lanes { w, .. } => Long::Widen {
                        signed: true,
                        from: w,
                        dst,
                        src,
                    },
                    Whole::Packed {
                        op: PackedOp::Cvtdq2pd,
                    } => Long::WidenFloats {
                        ints: true,
                        dst,
                        src,
                    },
                    _ => Long::WidenFloats {
                        ints: false,
                        dst,
                        src,
                    },
                };
                long(out, widen);
            }
            How::Zip => {
                if let Whole::Lanes { w, .. } = by {
                    // Rows that read two registers were paired for their zeros.
                    let is_noted = self.is_zero(f, b) && self.note_zeros(f, b);
                    if (is_noted && self.note_zeros(f, b2)) || a.n != a2.n {
                        let xmm = self.half(out, a);
                        let src = Xm::Xmm { xmm };
                        let widen = Long::Widen {
                            signed: false,
                            from: w,
                            dst,
                            src,
                        };
                        return long(out, widen);
                    }
                }
                let first = self.spread(out, a);
                let xmm = self.spread(out, b);
                long(
                    out,
                    Long::Vector {
                        by,
                        dst,
                        first,
                        src: Xm::Xmm { xmm },
                    },
                );
            }
        }
    }

    pub(super) fn join_ops(&mut self, f: &Func, out: &mut Func, one: Op, other: Op, how: How)
        requires { Sized out.old }
        ensures { Sized out.new × Grew out.old out.new }
    {
        match one {
            Op::Vector { .. } => self.join_vectors(f, out, one, other, how),
            Op::MixLanes {
                f: format,
                dst,
                first: a,
                src: Xm::Xmm { xmm: b },
            } => {
                let Op::MixLanes {
                    first: a2,
                    src: Xm::Xmm { xmm: b2 },
                    ..
                } = other
                else {
                    return;
                };
                let first = self.both(out, a, a2);
                let xmm = self.both(out, b, b2);
                long(
                    out,
                    Long::Mix {
                        f: format,
                        dst,
                        first,
                        src: Xm::Xmm { xmm },
                    },
                );
            }
            Op::VecLoad { dst, src } => long(out, Long::Load { dst, src }),
            Op::VecStore { dst, src } => {
                if let Op::VecStore { src: src2, .. } = other {
                    let src = self.both(out, src, src2);
                    long(out, Long::Store { dst, src });
                }
            }
            Op::ShiftLanes {
                op,
                w,
                dst,
                src,
                count,
            } => {
                if let Op::ShiftLanes { src: src2, .. } = other {
                    let src = self.both(out, src, src2);
                    long(
                        out,
                        Long::Shift {
                            op,
                            w,
                            dst,
                            src,
                            count,
                        },
                    );
                }
            }
            Op::Pshufd { dst, src, order } => {
                if let Op::Pshufd { src: src2, .. } = other {
                    let src = self.both(out, src, src2);
                    long(out, Long::Pshufd { dst, src, order });
                }
            }
            _ => {}
        }
    }
}
