// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each block reads before it writes it, and what it writes.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Checked use Numbers, RegIn };
ghost { from Rattle.mid_flow.specs.Crossing use Crossing, NumbersStay, RegsBelow };
ghost { from Rattle.mid_flow.specs.Listed use ListsOk };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized };
ghost { from Rattle.mid_flow.specs.TheConstants use live-WORDS as WORDS };

use crate::live::Live;
use ids::Label;
use mid::{BLOCKS, INSTS, REGS, Reg};
use support::bitset;

pub fn note_last_writes(live: &mut Live, block: Label)
    requires { LiveSized live.old × ((n : ℕ) × Crossing live.old n × RegsBelow live.old.regs n) }
    ensures {
        LiveSized live.new
        × (live.new.regs ≡ live.old.regs)
        × ((n : ℕ) → Crossing live.old n → RegsBelow live.old.regs n → Crossing live.new n)
        × (live.new.lists.nblocks ≡ live.old.lists.nblocks)
    }
{
    for k in 0..live.regs.len {
        let reg = live.regs.regs[k];
        live.mark_written(reg, block);
    }
}

/// Starts each block's entry set with what it exposes, and keeps the crossing registers that it writes.
pub fn sum_lists(live: &mut Live)
    requires {
        LiveSized live.old
        × ((f : Func) × Numbers live.old f
            × ListsOk live.old.lists f.nregs live.old.count
            × (f.nregs ≤ REGS))
        × (live.old.lists.nblocks * live.old.stride ≤ WORDS)
    }
    ensures { LiveSized live.new × NumbersStay live.old live.new }
{
    live.nkept = 0;
    for i in 0..live.lists.nblocks {
        sum_listed(live, i);
        live.kept_ends[i % BLOCKS] = live.nkept;
    }
}

fn sum_listed(live: &mut Live, nth: usize)
    requires {
        LiveSized live.old
        × ((f : Func) × Numbers live.old f
            × ListsOk live.old.lists f.nregs live.old.count
            × (f.nregs ≤ REGS))
        × (nth < live.old.lists.nblocks)
        × (nth * live.old.stride + live.old.stride ≤ WORDS)
    }
    ensures { LiveSized live.new × NumbersStay live.old live.new }
{
    let first = nth * live.stride;
    let from = live.lists.start_of(nth);
    let to = live.lists.end_of(nth);
    for k in from.read..to.read {
        let number = live.lists.read[k as usize];
        add_read(live, number, first);
    }
    for k in from.written..to.written {
        let reg = live.lists.written[k as usize];
        keep_written(live, reg);
    }
}

fn add_read(live: &mut Live, number: u32, first: usize)
    requires {
        LiveSized live.old × (number / 64 < live.old.stride) × (first + live.old.stride ≤ WORDS)
    }
    ensures { LiveSized live.new × NumbersStay live.old live.new }
{
    let end = first + live.stride;
    bitset::add(&mut live.entry[first..end], number);
}

fn keep_written(live: &mut Live, reg: Reg)
    requires { LiveSized live.old × RegIn live.old reg.id }
    ensures { LiveSized live.new × NumbersStay live.old live.new }
{
    let r = reg.id as usize;
    if live.crosses[r] && (live.nkept as usize) < INSTS {
        live.kept[live.nkept as usize] = live.number[r];
        live.nkept += 1;
    }
}
