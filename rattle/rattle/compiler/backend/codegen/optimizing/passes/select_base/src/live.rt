// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which registers are live after the current instruction. A block is walked backwards from its
//! live-out set.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized, NumberIn, RowIn };
ghost {
  from Rattle.select_base.specs.Views use
    Did, Kept, Marked, Ready as Ready_, RegOk, TablesSeen, TablesSized, live_in, live_of, mid_block,
    needed, noted_in, tables, written_of
};
ghost { from RattleLemmas.Tests use Passes as T, is_one_of as has_key };

use crate::chip::Chip;
use crate::cx::{CxOf, Seen, Tables};
use ids::Label;
use mid::Reg;
use mid_func::regs;

pub fn is_live(s: &Tables, current: Label, r: Reg) -> bool
    requires {
        TablesSized s.now
        × (r.id < REGS)
        × LiveSized s.now.flow
        × RowIn s.now.flow s.now.graph current.id
        × NumberIn s.now.flow s.now.graph r.id
    }
    ensures { result ≡ live_in s.now current.id r.id }
{
    if let Seen::In { block, live } = s.seen[r.id as usize] {
        if block.id == current.id {
            return live;
        }
    }
    s.flow.at_exit(&s.graph, current, r)
}

fn mark(s: &mut Tables, block: Label, r: Reg, live: bool)
    requires { TablesSized s.old × (r.id < REGS) }
    ensures { TablesSized s.new × Marked s.old s.new block.id r.id live }
{
    s.seen[r.id as usize] = Seen::In { block, live };
}

/// Whether a register that the current instruction writes is live after it.
pub fn is_needed<S: Chip>(cx: &mut CxOf<S>) -> bool
    requires ready_at {
        Ready_ S-Chip.chip cx.old × (cx.old.at < cx.old.first + (mid_block cx.old).insts.len)
    }
    ensures {
        Did S-Chip.chip cx.old cx.new []
        × (result ≡ needed cx.old)
        × ((tables cx.new).nreads ≡ (tables cx.old).nreads)
    }
{
    regs::writes(cx.f, &cx.f.insts[cx.at as usize], &mut cx.s.list);
    for k in 0..cx.s.list.len {
        if is_live(cx.s, cx.block, cx.s.list.regs[k]) {
            return true;
        }
    }
    false
}

/// Marks the registers that the current instruction writes as dead before it.
pub fn kill_writes<S: Chip>(cx: &mut CxOf<S>)
    requires ready_at {
        Ready_ S-Chip.chip cx.old × (cx.old.at < cx.old.first + (mid_block cx.old).insts.len)
    }
    ensures {
        Ready_ S-Chip.chip cx.new
        × ((q : ℕ) → live_of cx.new q ≡ (live_of cx.old q && not (has_key (written_of cx.old) q)))
        × Kept cx.old cx.new
    }
{
    regs::writes(cx.f, &cx.f.insts[cx.at as usize], &mut cx.s.list);
    for k in 0..cx.s.list.len {
        let r = cx.s.list.regs[k];
        mark(cx.s, cx.block, r, false);
    }
}

/// Marks the register as dead before the block's end, whose code is to write it.
pub fn take_over<S: Chip>(cx: &mut CxOf<S>, r: Reg)
    requires ready_reg { Ready_ S-Chip.chip cx.old × RegOk cx.old r }
    ensures {
        Ready_ S-Chip.chip cx.new
        × ((q : ℕ) → live_of cx.new q ≡ (live_of cx.old q && not (has_key (r.id ∷ []) q)))
        × Kept cx.old cx.new
    }
{
    mark(cx.s, cx.block, r, false);
}

/// Marks the registers that the code just emitted reads as live before it.
pub fn revive_reads(s: &mut Tables, block: Label)
    requires {
        TablesSized s.old
        × (s.old.nreads ≤ 272)
        × ((q : ℕ) → T (has_key (noted_in s.old) q) → q < REGS)
    }
    ensures {
        TablesSized s.new
        × ((q : ℕ)
            → live_in s.new block.id q ≡ (has_key (noted_in s.old) q || live_in s.old block.id q))
        × (s.new.nreads ≡ 0)
        × (s.new.flow ≡ s.old.flow)
        × (s.new.graph ≡ s.old.graph)
        × (s.new.full ≡ s.old.full)
        × ((n : ℕ) → TablesSeen s.old n (block.id + 1) → TablesSeen s.new n (block.id + 1))
    }
{
    for k in 0..s.nreads {
        let r = s.reads[k];
        mark(s, block, r, true);
    }
    s.nreads = 0;
}
