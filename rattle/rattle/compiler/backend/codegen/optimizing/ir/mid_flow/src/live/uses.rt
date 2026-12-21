// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tells `entries` what each block reads and writes.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Crossing use NumbersOn, NumbersStay };
ghost { from Rattle.mid_flow.specs.Entries use Noting, RowsStay };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized };

use crate::graph::Graph;
use crate::live::Live;
use mid::{Func, Reg};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    Read,
    Write,
}

impl Access {
    /// The bit as what is read and what is written.
    fn of(self, bit: u64) -> (u64, u64) {
        match self {
            Access::Read => (bit, 0),
            Access::Write => (0, bit),
        }
    }
}

/// The last block comes first, so that each word's uses go up.
pub fn note_all(live: &mut Live, g: &Graph, f: &Func)
    requires {
        Sized f.now
        × Shaped f.now
        × Flowing f.now g.now
        × LiveSized live.old
        × Noting live.old f.now g.now.norder
        × (live.old.lists.nblocks ≤ g.now.norder)
    }
    ensures {
        LiveSized live.new
        × NumbersOn live.old live.new
        × RowsStay live.old.entries live.new.entries
        × Noting live.new f.now g.now.norder
    }
{
    let mut rank = live.lists.nblocks;
    while rank > 0 {
        rank -= 1;
        note_lists(live, rank);
    }
}

fn note_lists(live: &mut Live, rank: usize)
    requires {
        LiveSized live.old
        × ((f : Func) × (nb : ℕ) × Noting live.old f nb × (rank < nb))
        × (rank < live.old.lists.nblocks)
    }
    ensures {
        LiveSized live.new
        × NumbersOn live.old live.new
        × RowsStay live.old.entries live.new.entries
        × ((f : Func) → (nb : ℕ) → Noting live.old f nb → rank < nb → Noting live.new f nb)
    }
{
    let from = live.lists.start_of(rank);
    let to = live.lists.end_of(rank);
    for k in from.read..to.read {
        let number = live.lists.read[k as usize];
        note_number(live, rank, number, Access::Read);
    }
    for k in from.written..to.written {
        let reg = live.lists.written[k as usize];
        note_register(live, rank, reg, Access::Write);
    }
}

fn note_register(live: &mut Live, rank: usize, reg: Reg, access: Access)
    requires {
        LiveSized live.old
        × ((f : Func) × (nb : ℕ) × Noting live.old f nb × (rank < nb) × (reg.id < f.nregs))
    }
    ensures {
        LiveSized live.new
        × NumbersStay live.old live.new
        × RowsStay live.old.entries live.new.entries
        × ((f : Func) → (nb : ℕ) → Noting live.old f nb → rank < nb → Noting live.new f nb)
    }
{
    if live.crosses[reg.id as usize] {
        note_number(live, rank, live.number[reg.id as usize], access);
    }
}

fn note_number(live: &mut Live, rank: usize, number: u32, access: Access)
    requires {
        LiveSized live.old
        × ((f : Func) × (nb : ℕ) × Noting live.old f nb × (rank < nb))
        × (number < live.old.count)
    }
    ensures {
        LiveSized live.new
        × NumbersStay live.old live.new
        × RowsStay live.old.entries live.new.entries
        × ((f : Func) → (nb : ℕ) → Noting live.old f nb → rank < nb → Noting live.new f nb)
    }
{
    let (reads, writes) = access.of(1 << (number % 64));
    live.entries.note(rank, number as usize / 64, reads, writes);
}
