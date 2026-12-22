// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operands of two operations, side by side. A field of the second operation ends in 2. Of two
//! operands, `x` is the one before allocation and `l` the one after.

ghost { from Rattle.alloc_theory.specs.Alike use SameAddress };
ghost { from Rattle.low_pairs.specs.Pairing use Step, reads_of };
ghost { from Rattle.wide_x64_low.specs.Low use x64 };
ghost { from Rattle.x64_machine.specs.Same use SameLane, SameRm, SameXm, rm_pairs };
ghost { from RattleLemmas.Tests use Passes as T };

use low_pairs::Pairs;
use machine::Width;
use x64::{Imm, Lane, Mem, Rm, Xm};

/// Reads the registers of two addresses.
pub fn address(p: &mut Pairs, x: Mem, l: Mem)
    requires { p.old.nreads < 3 }
    ensures { Step p.old p.new 2 [] × (T p.new.alike → SameAddress x64 (reads_of p.new) x l) }
{
    let alike = p.alike;
    p.alike = false;
    match x {
        Mem::Base { base, disp } => {
            if let Mem::Base {
                base: base2,
                disp: disp2,
            } = l
            {
                p.alike = alike && disp == disp2;
                p.read(base, base2);
            }
        }
        Mem::Indexed {
            base,
            index,
            scale,
            disp,
        } => {
            if let Mem::Indexed {
                base: base2,
                index: index2,
                scale: scale2,
                disp: disp2,
            } = l
            {
                p.alike = alike && scale == scale2 && disp == disp2;
                p.read(base, base2);
                p.read(index, index2);
            }
        }
        Mem::Scaled { index, scale, disp } => {
            if let Mem::Scaled {
                index: index2,
                scale: scale2,
                disp: disp2,
            } = l
            {
                p.alike = alike && scale == scale2 && disp == disp2;
                p.read(index, index2);
            }
        }
    }
}

pub fn read_rm(p: &mut Pairs, x: Rm, l: Rm)
    requires { p.old.nreads < 3 }
    ensures { Step p.old p.new 2 [] × (T p.new.alike → SameRm (reads_of p.new) x l) }
{
    match x {
        Rm::Reg { reg } => match l {
            Rm::Reg { reg: reg2 } => p.read(reg, reg2),
            Rm::Mem { .. } => p.alike = false,
        },
        Rm::Mem { mem } => match l {
            Rm::Mem { mem: mem2 } => address(p, mem, mem2),
            Rm::Reg { .. } => p.alike = false,
        },
    }
}

pub fn read_xm(p: &mut Pairs, x: Xm, l: Xm)
    requires { p.old.nreads < 3 }
    ensures { Step p.old p.new 2 [] × (T p.new.alike → SameXm (reads_of p.new) x l) }
{
    match x {
        Xm::Xmm { xmm } => match l {
            Xm::Xmm { xmm: xmm2 } => p.read_xmm(xmm, xmm2),
            Xm::Mem { .. } => p.alike = false,
        },
        Xm::Mem { mem } => match l {
            Xm::Mem { mem: mem2 } => address(p, mem, mem2),
            Xm::Xmm { .. } => p.alike = false,
        },
    }
}

pub fn read_lane(p: &mut Pairs, x: Lane, l: Lane)
    requires { p.old.nreads < 3 }
    ensures { Step p.old p.new 2 [] × (T p.new.alike → SameLane (reads_of p.new) x l) }
{
    match x {
        Lane::Xmm { xmm } => match l {
            Lane::Xmm { xmm: xmm2 } => p.read_xmm(xmm, xmm2),
            _ => p.alike = false,
        },
        Lane::Mem { mem } => match l {
            Lane::Mem { mem: mem2 } => address(p, mem, mem2),
            _ => p.alike = false,
        },
    }
}

/// Whether two widenings are of one form.
pub fn same_grow(
    signed: bool,
    from: Width,
    to: Width,
    signed2: bool,
    from2: Width,
    to2: Width,
) -> bool
    ensures { T result → (signed ≡ signed2) × (from ≡ from2) × (to ≡ to2) }
{
    if signed != signed2 {
        return false;
    }
    if from != from2 {
        return false;
    }
    to == to2
}

/// Adds a write of two registers. Memory needs none: `read_rm` has paired its address.
pub fn write_rm(p: &mut Pairs, x: Rm, l: Rm)
    requires { p.old.nwrites < 2 }
    ensures { Step p.old p.new 0 (rm_pairs x l) }
{
    if let Rm::Reg { reg } = x {
        if let Rm::Reg { reg: reg2 } = l {
            p.write(reg, reg2);
        }
    }
}

pub fn same_imm(x: Imm, l: Imm) -> bool
    ensures { T result → x ≡ l }
{
    match x {
        Imm::I8 { bits } => match l {
            Imm::I8 { bits: bits2 } => bits == bits2,
            _ => false,
        },
        Imm::I16 { bits } => match l {
            Imm::I16 { bits: bits2 } => bits == bits2,
            _ => false,
        },
        Imm::I32 { bits } => match l {
            Imm::I32 { bits: bits2 } => bits == bits2,
            _ => false,
        },
        Imm::I64 { value } => match l {
            Imm::I64 { value: value2 } => value == value2,
            _ => false,
        },
    }
}
