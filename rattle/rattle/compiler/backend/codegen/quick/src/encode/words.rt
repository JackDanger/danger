// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instructions on words.

ghost { from Rattle.flat.specs.Internal.Writing.Bytes use Puts, laid_extension };
ghost {
  from Rattle.flat.specs.Internal.Writing.Forms use
    IsMemory, IsOperand, IsSize, IsSmall, IsWidth, alu_of, bits_of, extension, imm_of, instruction,
    mem_of, rm_of, shift_by_of, shift_of, signed, size_of, sync_of, wide_of, width_of
};
ghost { from Rattle.flat.specs.Written use Adds };
ghost { from Rattle.flat_machine.specs.Internal.Selected use condition_of, register };
ghost { use Rattle.flat_machine.specs.Lines };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.x64.types use Inst, Narrow, Op-Type as Op, Rm as Operands_Rm_, UnaryOp };
ghost { from RattleTables.Table use IsIn };

use super::{DIRECT, Encoder, Rm, direct};
use flat_ir::{ATOMIC_LOAD, FETCH_ADD, RAX, SAR, SHL, SWAP, byte, fits, low};

#[inline(always)]
pub fn mov<level l>(out: &mut Encoder, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × (to < 16) × IsOperand from
        → Adds out.old out.new [ instruction (Op.Mov (size_of width) (register to) (rm_of from)) ]
    }
{
    out.op(width, 0x8B, to, from);
}

#[inline(always)]
pub fn constant<level l>(out: &mut Encoder, to: u8, word: u64)
where
    l >= 1,
    logic l
    ensures { to < 16 → Adds out.old out.new [ instruction (Op.Const (register to) word) ] }
{
    if word >> 32 == 0 {
        out.with_register(4, 0xB8, to);
        out.four(low(word));
    } else if fits(word, 32) {
        out.op(8, 0xC7, 0, direct(to));
        out.four(low(word));
    } else {
        out.with_register(8, 0xB8, to);
        out.four(low(word));
        out.four(low(word >> 32));
    }
}

#[inline(always)]
pub fn store<level l>(out: &mut Encoder, width: u8, to: Rm, from: u8)
where
    l >= 1,
    logic l
    ensures {
        IsWidth width × IsMemory to × (from < 16)
        → Adds out.old out.new
            [ instruction (Op.Store (width_of width) (mem_of to) (register from)) ]
    }
{
    out.op(width, if width == 1 { 0x88 } else { 0x89 }, from, to);
}

#[inline(always)]
pub fn store_constant<level l>(out: &mut Encoder, width: u8, to: Rm, word: u64)
where
    l >= 1,
    logic l
    ensures {
        ((width ≡ 1) ⊎ IsSize width) × IsMemory to
        → Adds out.old out.new [ instruction (Op.StoreImm (mem_of to) (imm_of width word)) ]
    }
{
    if width == 1 {
        out.op(4, 0xC6, 0, to);
        out.byte(byte(low(word)));
    } else {
        out.op(width, 0xC7, 0, to);
        out.four(low(word));
    }
}

#[inline(always)]
fn extending(out: &mut Encoder, to: u8, from: Rm, width: u8, is_signed: bool)
    ensures {
        IsWidth width × IsOperand from
        → Puts out.old out.new (laid_extension (to % 16) (rm_of from) width is_signed)
    }
{
    let wide = if is_signed || width == 8 {
        8
    } else if width == 1 && from.scale == DIRECT {
        1
    } else {
        4
    };
    let opcode = match width {
        1 | 2 => width as u32 + 0x1B5 + is_signed as u32 * 8,
        4 if is_signed => 0x63,
        _ => 0x8B,
    };
    out.op(wide, opcode, to, from);
}

pub fn extend<level l>(out: &mut Encoder, to: u8, from: Rm, width: u8, is_signed: bool)
where
    l >= 1,
    logic l
    ensures {
        IsWidth width × (to < 16) × IsOperand from
        → Adds out.old out.new [ instruction (extension to from width is_signed) ]
    }
{
    extending(out, to, from, width, is_signed);
}

#[inline(always)]
pub fn lea<level l>(out: &mut Encoder, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × (to < 16) × IsMemory from
        → Adds out.old out.new [ instruction (Op.Lea (size_of width) (register to) (mem_of from)) ]
    }
{
    out.op(width, 0x8D, to, from);
}

#[inline(always)]
pub fn alu<level l>(out: &mut Encoder, operator: u8, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        (operator < 8) × IsSize width × (to < 16) × IsOperand from
        → Adds out.old out.new
            [ instruction (Op.Alu (alu_of operator) (width_of width) (register to) (rm_of from)) ]
    }
{
    out.op(width, operator as u32 * 8 + 3, to, from);
}

pub fn immediate<level l>(out: &mut Encoder, operator: u8, width: u8, to: Rm, word: u64)
where
    l >= 1,
    logic l
    ensures {
        (operator < 8) × ((width ≡ 1) ⊎ IsSize width × IsSmall word) × IsOperand to
        → Adds out.old out.new
            [ instruction (Op.AluImm (alu_of operator) (rm_of to) (imm_of width word)) ]
    }
{
    if width == 1 {
        out.op(if to.base < 4 { 4 } else { 1 }, 0x80, operator, to);
        out.byte(byte(low(word)));
    } else if fits(word, 8) {
        out.op(width, 0x83, operator, to);
        out.byte(byte(low(word)));
    } else {
        out.op(width, 0x81, operator, to);
        out.four(low(word));
    }
}

#[inline(always)]
pub fn test<level l>(out: &mut Encoder, width: u8, own: u8)
where
    l >= 1,
    logic l
    ensures {
        ((width ≡ 1) ⊎ IsSize width) × (own < 16)
        → Adds out.old out.new
            [ instruction
                (Op.Test (width_of width) (Operands_Rm_.Reg (register own)) (register own)) ]
    }
{
    out.op(
        width,
        if width == 1 { 0x84 } else { 0x85 },
        own,
        direct(own),
    );
}

#[inline(always)]
pub fn shift<level l>(out: &mut Encoder, operator: u8, width: u8, own: u8, count: u8)
where
    l >= 1,
    logic l
    ensures {
        IsIn operator [ 0, 4, 5, 7 ] × IsSize width × (own < 16) × (count < 8 * width)
        → Adds out.old out.new
            [ instruction (
                Op.Shift
                  (shift_of operator)
                  (size_of width)
                  (Operands_Rm_.Reg (register own))
                  count) ]
    }
{
    out.op(width, 0xC1, operator, direct(own));
    out.byte(count);
}

/// `from` has no index.
#[inline(always)]
pub fn shift_by<level l>(out: &mut Encoder, operator: u8, width: u8, to: u8, from: Rm, count: u8)
where
    l >= 1,
    logic l
    ensures {
        IsIn operator [ 4, 5, 7 ]
          × IsSize width
          × (to < 16)
          × (count < 16)
          × IsOperand from
          × (from.index ≡ 4)
        → Adds out.old out.new
            [ instruction (
                Op.Three
                  (shift_by_of operator)
                  (size_of width)
                  (register to)
                  (rm_of from)
                  (register count)) ]
    }
{
    let which = if operator == SHL {
        1
    } else if operator == SAR {
        2
    } else {
        3
    };
    out.byte(0xC4);
    out.byte(0xE2 - to / 8 % 2 * 128 - from.base / 8 % 2 * 32);
    out.byte(width / 8 % 2 * 128 + (15 - count % 16) * 8 + which);
    out.byte(0xF7);
    out.operands(to, from);
}

#[inline(always)]
pub fn multiply<level l>(out: &mut Encoder, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × (to < 16) × IsOperand from
        → Adds out.old out.new [ instruction (Op.Imul (size_of width) (register to) (rm_of from)) ]
    }
{
    out.op(width, 0x1AF, to, from);
}

#[inline(always)]
pub fn multiply_by<level l>(out: &mut Encoder, width: u8, to: u8, from: Rm, word: u64)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × (to < 16) × IsOperand from × IsSmall word
        → Adds out.old out.new
            [ instruction (Op.ImulImm (size_of width) (register to) (rm_of from) (signed word)) ]
    }
{
    if fits(word, 8) {
        out.op(width, 0x6B, to, from);
        out.byte(byte(low(word)));
    } else {
        out.op(width, 0x69, to, from);
        out.four(low(word));
    }
}

#[inline(always)]
pub fn count<level l>(out: &mut Encoder, which: u8, width: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsIn which [ 0xB8, 0xBC, 0xBD ] × IsSize width × (to < 16) × IsOperand from
        → Adds out.old out.new
            [ instruction (Op.Bits (bits_of which) (size_of width) (register to) (rm_of from)) ]
    }
{
    out.op(width, 0xF3_0100 + which as u32, to, from);
}

#[inline(always)]
pub fn swap_bytes<level l>(out: &mut Encoder, width: u8, own: u8)
where
    l >= 1,
    logic l
    ensures {
        IsSize width × (own < 16)
        → Adds out.old out.new
            [ instruction
                (Op.Unary UnaryOp.Swap (width_of width) (Operands_Rm_.Reg (register own))) ]
    }
{
    let rex = width / 8 % 2 * 8 + own / 8;
    out.byte_if(rex != 0, 0x40 + rex);
    out.byte(0x0F);
    out.byte(0xC8 + own % 8);
}

/// A multiplication or a division on `rdx` and `rax`.
#[inline(always)]
pub fn wide<level l>(out: &mut Encoder, operator: u8, width: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        IsIn operator [ 4, 5, 6, 7 ] × IsSize width × IsOperand from
        → Adds out.old out.new
            [ instruction (Op.Wide (wide_of operator) (size_of width) (rm_of from)) ]
    }
{
    out.op(width, 0xF7, operator, from);
}

#[inline(always)]
pub fn spread_sign<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ instruction (Op.Cdq Size.S64) ] }
{
    out.byte(0x48);
    out.byte(0x99);
}

pub fn move_if<level l>(out: &mut Encoder, condition: u8, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        (condition < 16) × (to < 16) × IsOperand from
        → Adds out.old out.new
            [ instruction
                (Op.Cmov (condition_of condition) (size_of 8) (register to) (rm_of from)) ]
    }
{
    out.op(8, 0x140 + condition as u32, to, from);
}

pub fn move_unless_below<level l>(out: &mut Encoder, to: u8, from: Rm)
where
    l >= 1,
    logic l
    ensures {
        (to < 16) × IsOperand from
        → Adds out.old out.new
            [ instruction (Op.Cmov (condition_of 3) (size_of 8) (register to) (rm_of from)) ]
    }
{
    out.op(8, 0x143, to, from);
}

#[inline(always)]
pub fn set_byte<level l>(out: &mut Encoder, condition: u8, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (condition < 16) × (to < 16)
        → Adds out.old out.new
            [ instruction (Op.Set (condition_of condition) (Operands_Rm_.Reg (register to))) ]
    }
{
    out.op(1, 0x190 + condition as u32, 0, direct(to));
}

/// Any atomic operation but a store.
#[inline(always)]
pub fn sync<level l>(out: &mut Encoder, which: u8, width: u8, word: Rm, own: u8)
where
    l >= 1,
    logic l
    ensures {
        IsIn which [ 0, 2, 3, 4 ] × IsWidth width × IsMemory word × (own < 16)
        → Adds out.old out.new
            [ Lines.plain
                (Inst.Sync (sync_of which) (width_of width) (mem_of word) (register own)) ]
    }
{
    let wide = (width > 1) as u32;
    match which {
        ATOMIC_LOAD => extending(out, own, word, width, false),
        SWAP => out.op(width, wide + 0x86, own, word),
        FETCH_ADD => out.op(width, wide + 0xF0_01C0, own, word),
        _ => out.op(width, wide + 0xF0_01B0, own, word),
    }
}

#[inline(always)]
pub fn exchange<level l>(out: &mut Encoder, first: u8, second: u8)
where
    l >= 1,
    logic l
    ensures { (first < 16) × (second < 16) → Adds out.old out.new [ Lines.exchanges first second ] }
{
    out.op(8, 0x87, first, direct(second));
}
