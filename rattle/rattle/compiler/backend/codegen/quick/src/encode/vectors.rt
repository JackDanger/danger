// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instructions on the lanes of `xmm` registers.

ghost { from Rattle.flat.specs.Internal.Writing.Bytes use Puts };
ghost {
  from Rattle.flat.specs.Internal.Writing.Forms use
    IsShifted, IsSize, IsXmm, instruction, vexed, width_of, xmm
};
ghost { from Rattle.flat.specs.Written use Adds };
ghost { from Rattle.flat_ir.specs.Operators use lane_of, lane_shift_of, whole_of };
ghost { from Rattle.flat_ir.specs.Program use has_lanes };
ghost { from Rattle.flat_machine.specs.Internal.Selected use register };
ghost { from Rattle.flat_machine.specs.Internal.Spelling use IsCarried, reading_bytes };
ghost { from Rattle.flat_machine.specs.Lines use spreads };
ghost { from Rattle.x64.types use Op-Type as Op, Xm };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from std.Option use some };

use super::{Encoder, direct};
use flat_ir::*;
use machine::{Float, FloatUn, Vreg, Width};
use x64::{Coding, FloatLaneOp, Inst, LaneOp, Op, PackedOp, ShiftOp, Whole, Xm};

#[total]
fn lane(width: u8) -> Width
    ensures { result ≡ lane_of width }
{
    match width {
        1 => Width::W8,
        2 => Width::W16,
        4 => Width::W32,
        _ => Width::W64,
    }
}

#[total]
fn whole(code: u8, width: u8) -> Whole
    requires { IsTrue (has_lanes code width) }
    ensures { whole_of code width ≡ some result }
{
    if code >= LANE_ALIGN {
        return Whole::Align {
            skip: code - LANE_ALIGN,
        };
    }
    let (w, f) = (
        lane(width),
        if width == 4 { Float::F32 } else { Float::F64 },
    );
    match code {
        LANE_ADD => Whole::Lanes { op: LaneOp::Add, w },
        LANE_SUB => Whole::Lanes { op: LaneOp::Sub, w },
        LANE_MULTIPLY => Whole::Lanes { op: LaneOp::Mul, w },
        LANE_EQUAL => Whole::Lanes { op: LaneOp::Eq, w },
        LANE_GREATER => Whole::Lanes { op: LaneOp::Gt, w },
        LANE_MIN_SIGNED => Whole::Lanes {
            op: LaneOp::MinSigned,
            w,
        },
        LANE_MAX_SIGNED => Whole::Lanes {
            op: LaneOp::MaxSigned,
            w,
        },
        LANE_MIN => Whole::Lanes {
            op: LaneOp::MinUnsigned,
            w,
        },
        LANE_MAX => Whole::Lanes {
            op: LaneOp::MaxUnsigned,
            w,
        },
        LANE_ADD_CLAMPED => Whole::Lanes {
            op: LaneOp::AddClamped,
            w,
        },
        LANE_SUB_CLAMPED => Whole::Lanes {
            op: LaneOp::SubClamped,
            w,
        },
        LANE_ADD_CLAMPED_SIGNED => Whole::Lanes {
            op: LaneOp::AddClampedSigned,
            w,
        },
        LANE_SUB_CLAMPED_SIGNED => Whole::Lanes {
            op: LaneOp::SubClampedSigned,
            w,
        },
        LANE_AND => Whole::Packed {
            op: PackedOp::Andps,
        },
        LANE_AND_NOT => Whole::Packed {
            op: PackedOp::Andnps,
        },
        LANE_OR => Whole::Packed { op: PackedOp::Orps },
        LANE_XOR => Whole::Packed {
            op: PackedOp::Xorps,
        },
        LANE_PICK => Whole::Packed {
            op: PackedOp::Pshufb,
        },
        LANE_UNPACK_LOW => Whole::Lanes {
            op: LaneOp::UnpackLow,
            w,
        },
        LANE_UNPACK_HIGH => Whole::Lanes {
            op: LaneOp::UnpackHigh,
            w,
        },
        LANE_MAGNITUDE => Whole::Lanes {
            op: LaneOp::Magnitude,
            w,
        },
        LANE_EXTEND => Whole::Lanes {
            op: LaneOp::Extend,
            w,
        },
        LANE_PACK_WORDS_SIGNED => Whole::Packed {
            op: PackedOp::Packsswb,
        },
        LANE_PACK_DOUBLES_SIGNED => Whole::Packed {
            op: PackedOp::Packssdw,
        },
        LANE_PACK_WORDS => Whole::Packed {
            op: PackedOp::Packuswb,
        },
        LANE_PACK_DOUBLES => Whole::Packed {
            op: PackedOp::Packusdw,
        },
        LANE_MULTIPLY_LONG => Whole::Packed {
            op: PackedOp::Pmuludq,
        },
        LANE_MULTIPLY_LONG_SIGNED => Whole::Packed {
            op: PackedOp::Pmuldq,
        },
        LANE_MULTIPLY_HIGH => Whole::Packed {
            op: PackedOp::Pmulhuw,
        },
        LANE_MULTIPLY_HIGH_SIGNED => Whole::Packed {
            op: PackedOp::Pmulhw,
        },
        LANE_DISTANCES => Whole::Packed {
            op: PackedOp::Psadbw,
        },
        LANE_ALL_LEFT => Whole::ShiftAll {
            op: ShiftOp::Shl,
            w,
        },
        LANE_ALL_RIGHT => Whole::ShiftAll {
            op: ShiftOp::Shr,
            w,
        },
        LANE_ALL_RIGHT_SIGNED => Whole::ShiftAll {
            op: ShiftOp::Sar,
            w,
        },
        LANE_EACH_LEFT => Whole::ShiftBy {
            op: ShiftOp::Shl,
            w,
        },
        LANE_EACH_RIGHT => Whole::ShiftBy {
            op: ShiftOp::Shr,
            w,
        },
        LANE_EACH_RIGHT_SIGNED => Whole::ShiftBy {
            op: ShiftOp::Sar,
            w,
        },
        LANE_FLOAT_ADD => Whole::Floats {
            op: FloatLaneOp::Add,
            f,
        },
        LANE_FLOAT_SUB => Whole::Floats {
            op: FloatLaneOp::Sub,
            f,
        },
        LANE_FLOAT_MULTIPLY => Whole::Floats {
            op: FloatLaneOp::Mul,
            f,
        },
        LANE_FLOAT_DIVIDE => Whole::Floats {
            op: FloatLaneOp::Div,
            f,
        },
        LANE_FLOAT_MIN => Whole::Floats {
            op: FloatLaneOp::Min,
            f,
        },
        LANE_FLOAT_MAX => Whole::Floats {
            op: FloatLaneOp::Max,
            f,
        },
        LANE_FLOAT_EQUAL => Whole::Floats {
            op: FloatLaneOp::Eq,
            f,
        },
        LANE_FLOAT_LESS => Whole::Floats {
            op: FloatLaneOp::Lt,
            f,
        },
        LANE_FLOAT_LESS_OR_EQUAL => Whole::Floats {
            op: FloatLaneOp::Le,
            f,
        },
        LANE_FLOAT_NOT_EQUAL => Whole::Floats {
            op: FloatLaneOp::Ne,
            f,
        },
        LANE_FLOAT_ROOT => Whole::Floats {
            op: FloatLaneOp::Of { op: FloatUn::Sqrt },
            f,
        },
        LANE_FLOAT_TO_ZERO => Whole::Floats {
            op: FloatLaneOp::Of { op: FloatUn::Trunc },
            f,
        },
        LANE_FLOAT_DOWN => Whole::Floats {
            op: FloatLaneOp::Of { op: FloatUn::Floor },
            f,
        },
        LANE_FLOAT_UP => Whole::Floats {
            op: FloatLaneOp::Of { op: FloatUn::Ceil },
            f,
        },
        LANE_INTS_TO_SINGLES => Whole::Packed {
            op: PackedOp::Cvtdq2ps,
        },
        LANE_SINGLES_TO_INTS => Whole::Packed {
            op: PackedOp::Cvttps2dq,
        },
        LANE_SINGLES_TO_DOUBLES => Whole::Packed {
            op: PackedOp::Cvtps2pd,
        },
        LANE_DOUBLES_TO_SINGLES => Whole::Packed {
            op: PackedOp::Cvtpd2ps,
        },
        LANE_INTS_TO_DOUBLES => Whole::Packed {
            op: PackedOp::Cvtdq2pd,
        },
        LANE_DOUBLES_TO_INTS => Whole::Packed {
            op: PackedOp::Cvttpd2dq,
        },
        _ => Whole::Spread { w },
    }
}

#[inline(always)]
#[total]
fn xmm(register: u8) -> Vreg
    ensures { result ≡ xmm register }
{
    Vreg {
        n: (register % 16) as u32,
    }
}

pub fn lanes<level l>(out: &mut Encoder, code: u8, width: u8, to: u8, from: u8)
where
    l >= 1,
    logic l
    requires { IsTrue (has_lanes code width) }
    ensures {
        (by : _)
        → whole_of code width ≡ some by
        → Adds out.old out.new [ vexed (Op.Vector by (xmm to) (xmm to) (Xm.Xmm (xmm from))) ]
    }
{
    let (by, dst, src) = (whole(code, width), xmm(to), Xm::Xmm { xmm: xmm(from) });
    let op = Op::Vector {
        by,
        dst,
        first: dst,
        src,
    };
    out.general(&Inst::Op {
        coding: Coding::Vex,
        op,
    });
}

/// Puts the constant in `rax`, and reads it from that instruction's bytes, which is quicker than
/// moving it between registers.
pub fn spread<level l>(out: &mut Encoder, width: u8, to: u8, bits: u64)
where
    l >= 1,
    logic l
    requires { IsSize width }
    ensures {
        IsXmm to × IsCarried (lane_of width) bits
        → Adds out.old out.new [ spreads (lane_of width) (to - 16) bits ]
    }
{
    out.with_register(width, 0xB8, RAX);
    out.four(low(bits));
    if width == 8 {
        out.four(low(bits >> 32));
    }
    read_back(out, width, to % 16);
}

fn read_back<level l>(out: &mut Encoder, width: u8, to: u8)
where
    l >= 1,
    logic l
    requires { IsSize width × (to < 16) }
    ensures { Puts out.old out.new (reading_bytes (lane_of width) to) }
{
    out.byte(0xC4);
    out.byte(if to < 8 { 0xE2 } else { 0x62 });
    out.byte(0x79);
    out.byte(if width == 8 { 0x59 } else { 0x58 });
    out.byte(to % 8 * 8 + 5);
    out.byte(247 - width);
    out.byte(255);
    out.byte(255);
    out.byte(255);
}

#[total]
fn direction(operator: u8) -> ShiftOp
    ensures { result ≡ lane_shift_of operator }
{
    match operator {
        SHL => ShiftOp::Shl,
        SHR => ShiftOp::Shr,
        _ => ShiftOp::Sar,
    }
}

pub fn shift<level l>(out: &mut Encoder, operator: u8, width: u8, to: u8, from: u8, count: u8)
where
    l >= 1,
    logic l
    requires { IsShifted operator width }
    ensures {
        Adds out.old out.new
          [ vexed
              (Op.ShiftLanes (lane_shift_of operator) (lane_of width) (xmm to) (xmm from) count) ]
    }
{
    let (op, w, dst, src) = (direction(operator), lane(width), xmm(to), xmm(from));
    let op = Op::ShiftLanes {
        op,
        w,
        dst,
        src,
        count,
    };
    out.general(&Inst::Op {
        coding: Coding::Vex,
        op,
    });
}

/// Each two bits of `order` pick four bytes.
#[inline(always)]
pub fn shuffle<level l>(out: &mut Encoder, to: u8, from: u8, order: u8)
where
    l >= 1,
    logic l
    ensures {
        IsXmm to × IsXmm from
        → Adds out.old out.new [ instruction (Op.Pshufd (xmm to) (xmm from) order) ]
    }
{
    out.op(4, 0x66_0170, to, direct(from));
    out.byte(order);
}

#[inline(always)]
pub fn signs<level l>(out: &mut Encoder, width: u8, to: u8, from: u8)
where
    l >= 1,
    logic l
    ensures {
        IsIn width [ 1, 4, 8 ] × (to < 16) × IsXmm from
        → Adds out.old out.new [ instruction (Op.Signs (width_of width) (register to) (xmm from)) ]
    }
{
    let opcode = match width {
        1 => 0x66_01D7,
        4 => 0x150,
        _ => 0x66_0150,
    };
    out.op(4, opcode, to, direct(from));
}
