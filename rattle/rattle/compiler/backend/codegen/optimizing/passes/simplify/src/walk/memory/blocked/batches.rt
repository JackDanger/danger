// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much of a copy would wait.

ghost { from Rattle.simplify.specs.Walk.Told.Seeing use Sees };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };

use super::{Range, Sight, piece_of, waits};
use expand::parted::{Batches, MAX_BATCH, MAX_BATCHED};
use ids::{Label, Run};
use mid::{Addr, Base};

/// Whether half or more of what a copy reads would wait.
pub fn copy_waits(s: &Sight, src: Addr, len: u32, b: Label, before: Run) -> bool
    requires { Sees s.now × (len ≤ 160) × (b.id < BLOCKS) × (before.first + before.len ≤ INSTS) }
{
    let mut done = 0;
    let mut waiting = 0;
    while done < len {
        let piece = piece_of(len - done);
        let addr = Addr {
            base: src.base,
            index: src.index,
            disp: src.disp.saturating_add(done as i32),
        };
        if waits(s, Range { addr, len: piece }, b, before) {
            waiting += piece;
        }
        done += piece;
    }
    len <= 2 * waiting
}

/// The shortest copy of which one batch may go by words.
const MIN_BATCHED: u32 = 128;

/// The one batch of a long copy that would wait, as after a field was set. More cost too much. A
/// value that was built in the frame is often copied on, and the next copy would wait instead.
pub fn waiting_batch(s: &Sight, src: Addr, len: u32, b: Label, before: Run) -> Batches
    requires { Sees s.now × (b.id < BLOCKS) × (before.first + before.len ≤ INSTS) }
{
    if len < MIN_BATCHED || len > MAX_BATCHED || matches!(src.base, Base::Area) {
        return 0;
    }
    let (mut done, mut bit, mut found) = (0, 1, 0);
    while done < len {
        let addr = Addr {
            base: src.base,
            index: src.index,
            disp: src.disp.saturating_add(done as i32),
        };
        let piece = (len - done).min(MAX_BATCH);
        if waits(s, Range { addr, len: piece }, b, before) {
            found |= bit;
        }
        bit <<= 1;
        done += piece;
    }
    if Batches::count_ones(found) == 1 {
        found
    } else {
        0
    }
}
