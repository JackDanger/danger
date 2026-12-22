// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations on floats.

ghost {
  from Rattle.flat.specs.Internal.Writing.Effects use
    Compares, Computes, ComputesWith, IsGiven, IsTarget, Suits, Writes
};
ghost { from Rattle.flat.types use emit-Place as Places };
ghost { from Rattle.flat_ir.specs.Program use Program, op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds, Op as Ops };

use crate::emit::Place;
use crate::emit::places::{fetch, in_register, is_in, source};
use crate::encode::{DIRECT, Encoder, direct, floats};
use flat_ir::*;

pub fn compare<level l>(out: &mut Encoder, width: u8, left: Place, right: Place)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops)
        → IsGiven program op left right
          × (op.width ≡ width)
          × ((op.kind ≡ Kinds.Compare) ⊎ (op.kind ≡ Kinds.Branch))
        → ((op_at program op.a).class ≡ 16) ⊎ ((op_at program op.b).class ≡ 16)
        → Writes out.old out.new (Compares program op left right)
    }
{
    let (left, right) = (in_register(out, left, XMM15), source(out, right, XMM14));
    floats::compare_floats(out, width, left, right);
}

/// Gives the register with the result. Which NaN comes out depends on the operands' order.
pub fn binary<level l>(out: &mut Encoder, op: Op, left: Place, right: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op left right × IsTarget program op to × (op.kind ≡ Kinds.FloatBinary)
        → Writes out.old out.new (Computes program op left right to result)
    }
{
    let first = left;
    if let Place::Register(own) = first
        && own != to
    {
        let from = source(out, right, XMM14);
        floats::of_floats(out, op.x, op.width, to, own, from);
        return to;
    }
    in_place(out, op, left, right, to)
}

fn in_place<level l>(out: &mut Encoder, op: Op, left: Place, right: Place, to: u8) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op left right × IsTarget program op to × (op.kind ≡ Kinds.FloatBinary)
        → Writes out.old out.new (Computes program op left right to result)
    }
{
    let to = if !is_in(right, to) || is_in(left, to) {
        to
    } else {
        XMM15
    };
    fetch(out, to, left);
    let from = source(out, right, XMM14);
    floats::on_floats(out, op.x, op.width, to, from);
    to
}

/// Gives the register with the result.
pub fn mul_add<level l>(
    out: &mut Encoder,
    op: Op,
    left: Place,
    right: Place,
    addend: Place,
    to: u8,
) -> u8
where
    l >= 1,
    logic l
    ensures {
        (program : Program)
        → IsGiven program op left right
          × Suits program op.c addend
          × IsTarget program op to
          × ((op.kind ≡ Kinds.FloatMulAdd) × (op.x ≡ 0))
        → Writes out.old out.new (ComputesWith program op left right addend to result)
    }
{
    let is_read = is_in(left, to) | is_in(right, to);
    let to = if is_read { XMM15 } else { to };
    fetch(out, to, addend);
    let second = source(out, right, XMM14);
    let first = in_register(out, left, XMM14);
    floats::add_product(out, op.width, to, first, second);
    to
}

pub fn unary<level l>(out: &mut Encoder, op: Op, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (other : Places)
        → IsGiven program op value other × IsTarget program op to × (op.kind ≡ Kinds.FloatUnary)
        → Writes out.old out.new (Computes program op value other to to)
    }
{
    fetch(out, to, value);
    if op.x <= TO_ZERO {
        floats::round(out, op.x, op.width, to);
    } else {
        floats::on_floats(out, op.x, op.width, to, direct(to));
    }
}

pub fn from_bits<level l>(out: &mut Encoder, width: u8, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops) (other : Places)
        → IsGiven program op value other
          × IsTarget program op to
          × (op.kind ≡ Kinds.ToFloat)
          × (op.width ≡ width)
        → Writes out.old out.new (Computes program op value other to to)
    }
{
    let from = source(out, value, RAX);
    if from.scale == DIRECT {
        floats::to_xmm(out, width, to, from.base);
    } else {
        floats::load_float(out, width, to, from);
    }
}

pub fn to_bits<level l>(out: &mut Encoder, width: u8, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops) (other : Places)
        → IsGiven program op value other
          × IsTarget program op to
          × (op.kind ≡ Kinds.FromFloat)
          × (op.width ≡ width)
        → Writes out.old out.new (Computes program op value other to to)
    }
{
    let from = in_register(out, value, XMM15);
    floats::from_xmm(out, width, to, from);
}

pub fn from_integer<level l>(out: &mut Encoder, width: u8, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops) (other : Places)
        → IsGiven program op value other
          × IsTarget program op to
          × (op.kind ≡ Kinds.IntToFloat)
          × (op.width ≡ width)
        → Writes out.old out.new (Computes program op value other to to)
    }
{
    let from = source(out, value, RAX);
    floats::clear_float(out, to);
    floats::to_float(out, width, to, from);
}

pub fn to_integer<level l>(out: &mut Encoder, width: u8, value: Place, to: u8)
where
    l >= 1,
    logic l
    ensures {
        (program : Program) (op : Ops) (other : Places)
        → IsGiven program op value other
          × IsTarget program op to
          × (op.kind ≡ Kinds.FloatToInt)
          × (op.width ≡ width)
        → Writes out.old out.new (Computes program op value other to to)
    }
{
    let from = source(out, value, XMM15);
    floats::to_integer(out, width, to, from);
}
