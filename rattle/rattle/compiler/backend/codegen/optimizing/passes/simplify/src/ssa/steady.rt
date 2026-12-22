// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The registers that keep one name. A register that one block alone writes, under a name made in
//! that block, equals that name wherever a block starts, dead or not. So the check is told once,
//! and not at each block where the register is live.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Ssa use Lists };

use crate::link::Link;
use crate::ssa::Tables;
use equation_func::Tables as Equations;
use mid::{Func, REGS};
use mid_flow::live::Live;

const WORDS: usize = REGS / 64;

/// By the numbers of `Live`.
#[derive(Drop)]
pub struct Marks {
    /// One block at most names the register.
    pub is_alone: [bool; REGS],
    /// The registers for which no block needs an equation.
    pub told: [u64; WORDS],
}

impl Marks {
    pub fn clear(&mut self, live: &Live) {
        for k in 0..live.stride.min(WORDS) {
            self.told[k] = 0;
        }
    }

    pub fn told(&self, word: usize) -> u64 {
        self.told[word % WORDS]
    }

    fn tell(&mut self, number: usize) {
        self.told[number / 64 % WORDS] |= 1 << (number % 64);
    }

    /// The entry writes its parameters before any line, so it needs no equation for them. A havoc
    /// marked them as not alone. `propose` takes that back for one that another block writes.
    pub fn pass_params(&mut self, f: &Func, live: &Live)
        requires { Good f.now }
    {
        for k in 0..f.params.len {
            let param = f.results[(f.params.first + k) as usize].id as usize;
            if live.crosses[param] {
                let number = live.number[param] as usize % REGS;
                self.tell(number);
                self.is_alone[number] = true;
            }
        }
    }
}

/// Whether the list of writers, which leaves the entry out, names no block but the one in hand.
fn is_sole_writer(t: &Tables, number: usize, is_entry: bool) -> bool {
    match t.writers[number % REGS] {
        Link::End => true,
        Link::Row { row } => !is_entry
            && matches!(t.listed[row as usize % mid::INSTS].next, Link::End),
    }
}

/// Where a block's names begin: the row of the log, and the first register that it made.
#[derive(Clone, Copy)]
pub struct Start {
    pub logged: usize,
    pub made: usize,
    pub is_entry: bool,
}

/// Proposes the names that the block has just given.
pub fn propose(live: &Live, t: &mut Tables, eq: &mut Equations, start: Start)
    requires { (nb : ℕ) × (nr : ℕ) × (nw : ℕ) × Lists t.old nb nr nw × (nr ≤ REGS) }
    ensures {
        ((nb nr nw : ℕ) → Lists t.old nb nr nw → Lists t.new nb nr nw)
        × (eq.new.entries ≡ eq.old.entries)
        × (eq.new.state ≡ eq.old.state)
    }
{
    for k in start.logged..t.nlog {
        let old = t.log[k].old;
        let new = t.names[old.id as usize];
        let number = live.number[old.id as usize] as usize % REGS;
        let alone = t.steady.is_alone[number] && is_sole_writer(t, number, start.is_entry);
        t.steady.is_alone[number] = alone;
        if alone && new.id as usize >= start.made && check_rename::propose_steady(eq, old, new) {
            t.steady.tell(number);
        }
    }
}
