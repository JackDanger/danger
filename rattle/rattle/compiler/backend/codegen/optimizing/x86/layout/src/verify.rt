// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks on the emitted code: no virtual register is left, and each label is defined once.

ghost { from Rattle.x64_asm.specs.Fine use Below };
ghost { from Rattle.x64_asm.specs.TheConstants use LABELS };
ghost {
  from Rattle.x64_layout.specs.Fits use CodedInst, CodedItems, Encodes, ItemOk, ItemsNamed, Marked
};
ghost { from Rattle.x64_layout_theory.specs.Running use Room, Stand, items_of };
ghost { from RattleLemmas.Tests use Passes as T };

use x64::{Coding, Inst};
use x64_asm::{Code, Item, LABELS};

fn mark_labels(code: &Code, defined: &mut [bool; LABELS]) -> bool
    requires { Room code.now × ItemsNamed code.now }
    ensures { T result → Marked code.now defined.new }
{
    for k in 0..code.nlabels {
        defined[k] = false;
    }
    for k in 0..code.nitems {
        if let Item::Here { label } = code.items[k] {
            if defined[label.id as usize] {
                return false;
            }
            defined[label.id as usize] = true;
        }
    }
    true
}

/// Where `long`, the function uses the bits above 128, so an operation on vector registers needs
/// VEX: without it the bits stay, where Low's meaning clears them.
fn is_coded(inst: &Inst, long: bool) -> bool
    ensures { T result → T long → CodedInst inst.now }
{
    match *inst {
        Inst::Op {
            coding: Coding::Plain,
            op,
        } => !long || !x64_support::is_vector(op),
        _ => true,
    }
}

fn item_is_well_formed(item: &Item, defined: &[bool; LABELS], long: bool) -> bool
    requires { Below LABELS item.now }
    ensures { T result → ItemOk defined.now long item.now }
{
    match item {
        Item::Inst { inst } => x64_encode::can_encode(inst) && is_coded(inst, long),
        Item::Here { .. } | Item::Call { .. } | Item::CallVia { .. } | Item::Tail { .. } => true,
        Item::Jmp { to } | Item::Jcc { to, .. } => defined[to.id as usize],
        Item::AddrOf { dst, label } => dst.n < wide_x64_low::GPRS && defined[label.id as usize],
        Item::Address { dst, .. } => dst.n < wide_x64_low::GPRS,
        Item::Entry { table, to } => defined[table.id as usize] && defined[to.id as usize],
    }
}

pub fn is_well_formed(code: &Code, defined: &mut [bool; LABELS], long: bool) -> bool
    requires { Room code.now × ItemsNamed code.now }
    ensures {
        T result
        → Stand (items_of code.now)
          × Encodes (items_of code.now)
          × (T long → CodedItems (items_of code.now))
    }
{
    if !mark_labels(code, defined) {
        return false;
    }
    for k in 0..code.nitems {
        if !item_is_well_formed(&code.items[k], defined, long) {
            return false;
        }
    }
    true
}
