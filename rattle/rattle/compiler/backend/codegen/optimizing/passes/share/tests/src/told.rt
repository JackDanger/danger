// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a search may tell the check, and what it may not.

use crate::shapes::{RAX, RDI, RSI, arms};
use crate::write::{alu, jmp, jne, mov, open, ret};
use crate::{expect, zeroed};
use ids::Label;
use tails::{Told, Ways, apart};
use wide_low::BLOCKS;
use wide_x64_low::Func;
use x64::AluOp;
use x64_machine::X64;

fn ways(yes: u32, no: u32) -> Ways {
    Ways {
        yes: Label { id: yes },
        no: Label { id: no },
    }
}

/// Block 2 may have gone to block 4 by the empty block, and not by block 1, which has lines.
pub fn ways_must_land(f: &mut Func, whole: &mut Func) {
    let told: &mut Told = zeroed();
    let last: &mut [Label; BLOCKS] = zeroed();
    arms(f, AluOp::Sub, 1);
    f.blocks[2].term = f.blocks[1].term;
    told.nblocks = 5;
    told.ways[0] = ways(1, 2);
    told.ways[1] = ways(4, 4);
    told.ways[2] = ways(3, 3);
    told.ways[3] = ways(4, 4);
    expect("told 1", apart::write::<X64>(f, told, last, whole));
    told.ways[2] = ways(1, 1);
    expect("told 2", !apart::write::<X64>(f, told, last, whole));
    told.ways[2] = ways(3, 3);
    told.hops[4] = 1;
    expect("told 3", !apart::write::<X64>(f, told, last, whole));
}

/// Block 1 only jumps to block 3, but whole it holds a line, so the jump of block 0 goes on past
/// it. Block 2 holds a line of its own, so no jump goes on past that.
pub fn ways_may_go_on(f: &mut Func, whole: &mut Func) {
    let told: &mut Told = zeroed();
    let last: &mut [Label; BLOCKS] = zeroed();
    open(f, 4);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 3, 2);
    jmp(f, 1, 3);
    mov(f, RAX, RSI);
    jmp(f, 2, 3);
    mov(f, RAX, RDI);
    ret(f, 3);
    told.nblocks = 4;
    told.ways[0] = ways(1, 2);
    told.ways[1] = ways(3, 3);
    told.ways[2] = ways(3, 3);
    told.hops[1] = 1;
    expect("told 4", apart::write::<X64>(f, told, last, whole));
    told.ways[0] = ways(2, 2);
    expect("told 5", !apart::write::<X64>(f, told, last, whole));
}

/// The entry jumped to itself, so it can't now go on to a return.
pub fn a_loop_must_stay(f: &mut Func, whole: &mut Func) {
    let told: &mut Told = zeroed();
    let last: &mut [Label; BLOCKS] = zeroed();
    open(f, 2);
    jmp(f, 0, 1);
    ret(f, 1);
    told.nblocks = 1;
    told.ways[0] = ways(0, 0);
    expect(
        "leaving an endless loop is refused",
        !apart::write::<X64>(f, told, last, whole),
    );
}
