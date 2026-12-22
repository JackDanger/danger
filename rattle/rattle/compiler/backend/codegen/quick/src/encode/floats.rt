// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instructions on `xmm` registers.

ghost { from Rattle.flat.specs.Internal.Writing.Effects use operand_for };
ghost {
  from Rattle.flat.specs.Internal.Writing.Forms use
    IsMemory, IsOperand, IsSize, IsXmm, float_arithmetic, float_of, float_operation, instruction,
    mem_of, mix_of, rm_of, size_of, vexed, xm_of, xmm
};
ghost { from Rattle.flat.specs.Written use Adds };
ghost { from Rattle.flat.types use emit-Place as Place };
ghost { from Rattle.flat_machine.specs.Internal.Selected use register };
ghost { from Rattle.machine.types use Size };
ghost {
  from Rattle.x64.types use Op-Type as Op, Xm, vector-PackedOp as PackedOp, vector-Whole as Whole
};
ghost { from RattleTables.Table use IsIn };

use super::{Encoder, Rm, direct};

/// The prefix and escape of an instruction on one float.
#[inline(always)]
#[total]
fn scalar(width: u8) -> u32
    ensures { result ≡ cond (eqb width 8) 0xF20100 0xF30100 }
{
    if width == 8 { 0xF2_0100 } else { 0xF3_0100 }
}

#[inline(always)]
pub fn load_float<level l>(out: &mut Encoder, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × IsXmm to × IsMemory from
        → Adds out.old out.new
            [ instruction (Op.FloatLoad (float_of width) (xmm to) (mem_of from)) ]
    }
{
    out.op(4, scalar(width) + 0x10, to, from);
}

#[inline(always)]
pub fn store_float<level l>(out: &mut Encoder, width: u8, to: Rm, from: u8)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × IsMemory to × IsXmm from
        → Adds out.old out.new
            [ instruction (Op.FloatStore (float_of width) (mem_of to) (xmm from)) ]
    }
{
    out.op(4, scalar(width) + 0x11, from, to);
}

#[inline(always)]
pub fn move_float<level l>(out: &mut Encoder, to: u8, from: u8)
where
    l >= 1,
    logic l
    ensures {
        IsXmm to × IsXmm from → Adds out.old out.new [ instruction (Op.Movaps (xmm to) (xmm from)) ]
    }
{
    out.op(4, 0x128, to, direct(from));
}

#[inline(always)]
pub fn load_vector<level l>(out: &mut Encoder, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsXmm to × IsMemory from
        → Adds out.old out.new [ instruction (Op.VecLoad (xmm to) (mem_of from)) ]
    }
{
    out.op(4, 0x110, to, from);
}

#[inline(always)]
pub fn store_vector<level l>(out: &mut Encoder, to: Rm, from: u8)
where
    l >= 1,
    logic l
    ensures {
        IsMemory to × IsXmm from
        → Adds out.old out.new [ instruction (Op.VecStore (mem_of to) (xmm from)) ]
    }
{
    out.op(4, 0x111, from, to);
}

#[inline(always)]
pub fn to_xmm<level l>(out: &mut Encoder, width: u8, to: u8, from: u8)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × IsXmm to × (from < 16)
        → Adds out.old out.new [ instruction (Op.ToXmm (size_of width) (xmm to) (register from)) ]
    }
{
    out.op(width, 0x66_016E, to, direct(from));
}

#[inline(always)]
pub fn from_xmm<level l>(out: &mut Encoder, width: u8, to: u8, from: u8)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × (to < 16) × IsXmm from
        → Adds out.old out.new [ instruction (Op.FromXmm (size_of width) (register to) (xmm from)) ]
    }
{
    out.op(width, 0x66_017E, from, direct(to));
}

#[inline(always)]
pub fn on_floats<level l>(out: &mut Encoder, opcode: u8, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsIn opcode [ 0x51, 0x58, 0x59, 0x5A, 0x5C, 0x5E ]
          × IsSize width
          × IsXmm to
          × IsOperand from
        → Adds out.old out.new [ instruction (float_operation opcode width to from) ]
    }
{
    out.op(4, scalar(width) + opcode as u32, to, from);
}

/// Leaves both operands as they are.
pub fn of_floats<level l>(out: &mut Encoder, opcode: u8, width: u8, to: u8, left: u8, right: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsIn opcode [ 0x58, 0x59, 0x5C, 0x5E ]
          × IsSize width
          × (IsXmm to × IsXmm left)
          × IsOperand right
          × (right.index ≡ 4)
        → Adds out.old out.new [ vexed (float_arithmetic opcode width to left right) ]
    }
{
    let last = (15 - left % 16) * 8 + 2 + width / 8 % 2;
    if right.base < 8 {
        out.byte(0xC5);
        out.byte(128 - to / 8 % 2 * 128 + last);
    } else {
        out.byte(0xC4);
        out.byte(0xC1 - to / 8 % 2 * 128);
        out.byte(last);
    }
    out.byte(opcode);
    out.operands(to % 16, right);
}

/// To a whole number, in place.
#[inline(always)]
pub fn round<level l>(out: &mut Encoder, way: u8, width: u8, own: u8)
where
    l >= 1,
    logic l
    ensures {
        IsIn way [ 8, 9, 10, 11 ] × IsSize width × IsXmm own
        → Adds out.old out.new
            [ instruction (float_operation way width own (operand_for (Place.Register own))) ]
    }
{
    out.byte(0x66);
    out.byte_if(own % 16 >= 8, 0x45);
    out.byte(0x0F);
    out.byte(0x3A);
    out.byte(0x0A + width / 8 % 2);
    out.operands(own % 16, direct(own));
    out.byte(way);
}

/// Adds the product of the other two, rounded once.
pub fn add_product<level l>(out: &mut Encoder, width: u8, to: u8, left: u8, right: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × IsXmm to × IsXmm left × IsOperand right × (right.index ≡ 4)
        → Adds out.old out.new [ vexed (Op.Fma (float_of width) (xmm to) (xmm left) (xm_of right)) ]
    }
{
    out.byte(0xC4);
    out.byte(0xE2 - to / 8 % 2 * 128 - right.base / 8 % 2 * 32);
    out.byte(width / 8 % 2 * 128 + (15 - left % 16) * 8 + 1);
    out.byte(0xB9);
    out.operands(to % 16, right);
}

/// The same in each lane.
pub fn add_products<level l>(out: &mut Encoder, width: u8, to: u8, left: u8, right: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × IsXmm to × IsXmm left × IsOperand right × (right.index ≡ 4)
        → Adds out.old out.new
            [ vexed (Op.MixLanes (mix_of width) (xmm to) (xmm left) (xm_of right)) ]
    }
{
    out.byte(0xC4);
    out.byte(0xE2 - to / 8 % 2 * 128 - right.base / 8 % 2 * 32);
    out.byte(width / 8 % 2 * 128 + (15 - left % 16) * 8 + 1);
    out.byte(0xB8);
    out.operands(to % 16, right);
}

#[inline(always)]
pub fn compare_floats<level l>(out: &mut Encoder, width: u8, left: u8, right: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × IsXmm left × IsOperand right
        → Adds out.old out.new [ instruction (Op.Ucomis (float_of width) (xmm left) (xm_of right)) ]
    }
{
    out.op(if width == 8 { 2 } else { 4 }, 0x12E, left, right);
}

#[inline(always)]
pub fn clear_float<level l>(out: &mut Encoder, to: u8)
where
    l >= 1,
    logic l
    ensures {
        IsXmm to
        → Adds out.old out.new
            [ instruction
                (Op.Vector (Whole.Packed PackedOp.Xorps) (xmm to) (xmm to) (Xm.Xmm (xmm to))) ]
    }
{
    out.op(4, 0x157, to, direct(to));
}

#[inline(always)]
pub fn to_float<level l>(out: &mut Encoder, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × IsXmm to × IsOperand from
        → Adds out.old out.new
            [ instruction (Op.IntToFloat (float_of width) Size.S64 (xmm to) (xmm to) (rm_of from)) ]
    }
{
    out.op(8, scalar(width) + 0x2A, to, from);
}

#[inline(always)]
pub fn to_integer<level l>(out: &mut Encoder, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × (to < 16) × IsOperand from
        → Adds out.old out.new
            [ instruction (Op.FloatToInt (float_of width) Size.S64 (register to) (xm_of from)) ]
    }
{
    out.op(8, scalar(width) + 0x2C, to, from);
}
