// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks layout's items.

ghost { from Rattle.o3_emission.specs.Rewritten use IsOrdinary, SparesReserved, WritesOrdinary };
ghost { from Rattle.o3_emit.specs.Internal use CallsOut, HasCode };
ghost { from Rattle.x64.specs.Exec use meaning };
ghost { from Rattle.x64_layout_theory.specs.Laid use Each };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };

use crate::convention::row;
use ids::FnId;
use low_func::regs::Locs;
use low_func::target::Machine;
use machine::Reg;
use o3_graph::{Graph, Target};
use wide_low::Loc;
use x64::{Inst, Op};
use x64_asm::Item;
use x64_machine::X64;

fn is_reserved(register: Reg) -> bool
    ensures { IsFalse result → IsOrdinary register.n }
{
    register.n == 14 || register.n == 15
}

fn writes_reserved(op: Op, written: &mut Locs) -> bool
    ensures { IsFalse result → Each WritesOrdinary (meaning op).writes }
{
    written.len = 0;
    X64::writes(op, written);
    for index in 0..written.len {
        if let Loc::Gpr { reg } = written.locs[index] {
            if is_reserved(reg) {
                return true;
            }
        }
    }
    false
}

fn has_code(graph: &Graph, id: FnId) -> bool
    ensures { IsTrue result → HasCode graph.now id.id }
{
    match row(graph, id) {
        Some(callee) => !matches!(callee.target, Target::Atomic(_)),
        None => false,
    }
}

fn item_is_ordinary(graph: &Graph, item: &Item, written: &mut Locs) -> bool
    ensures { IsTrue result → SparesReserved item.now × CallsOut graph.now item.now }
{
    match item {
        Item::Inst {
            inst: Inst::Op { op, .. },
        } => !writes_reserved(*op, written),
        Item::AddrOf { dst, .. } | Item::Address { dst, .. } => !is_reserved(*dst),
        Item::Call { callee } | Item::CallVia { callee } | Item::Tail { callee } => {
            has_code(graph, *callee)
        }
        Item::Inst {
            inst: Inst::Push { .. } | Inst::Pop { .. },
        } => false,
        _ => true,
    }
}

pub fn is_ordinary(graph: &Graph, items: &[Item]) -> bool
    ensures { IsTrue result → Each SparesReserved items.now × Each (CallsOut graph.now) items.now }
{
    let mut written = Locs::new();
    for item in items {
        if !item_is_ordinary(graph, item, &mut written) {
            return false;
        }
    }
    true
}
