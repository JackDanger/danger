// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adding to the code. Where there is no room the row is dropped and the code is marked `full`.

ghost { from Rattle.x64_asm.types use Item };
ghost {
  from Rattle.x64_layout_theory.specs.Running use Labeled, Pushes, PushesOp, PushesPlain, Room
};

use ids::Label;
use x64::{Coding, Inst, Op};
use x64_asm::{Code, ITEMS, Item, LABELS};
use x64_support::is_vector;

pub fn push(out: &mut Code, item: Item)
    requires { Room out.old }
    ensures { Pushes out.old out.new item × Room out.new }
{
    if out.nitems == ITEMS {
        out.full = true;
        return;
    }
    out.items[out.nitems] = item;
    out.nitems += 1;
}

pub fn push_inst(out: &mut Code, inst: Inst)
    requires { Room out.old }
    ensures { Pushes out.old out.new (Item.Inst inst) × Room out.new }
{
    push(out, Item::Inst { inst });
}

/// `verify` refuses an operation that has no bytes under its coding.
pub fn push_op(out: &mut Code, op: Op)
    requires { Room out.old }
    ensures { PushesOp out.old out.new op × Room out.new × PushesPlain out.old out.new op }
{
    let coding = if is_vector(op) {
        Coding::Vex
    } else {
        Coding::Plain
    };
    push_inst(out, Inst::Op { coding, op });
}

pub fn fresh_label(out: &mut Code) -> Label
    requires { Room out.old }
    ensures { Labeled out.old out.new result × Room out.new }
{
    if out.nlabels == LABELS {
        out.full = true;
        return Label { id: 0 };
    }
    out.nlabels += 1;
    Label {
        id: (out.nlabels - 1) as u32,
    }
}
