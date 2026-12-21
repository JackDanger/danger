// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Filled as liveness first reads the lines, so that it need not read them again: what each block
//! reads before writing it, and what it writes.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Listed use ListsOk, ListsSized };

use mid::{BLOCKS, INSTS, Reg};

/// Where a block's lists end.
#[derive(Clone, Copy)]
pub struct Ends {
    pub read: u32,
    pub written: u32,
}

#[derive(Drop)]
pub struct Lists {
    /// The numbers of the registers that the blocks read first, and the registers that they write.
    pub read: [u32; INSTS],
    pub nread: usize,
    pub written: [Reg; INSTS],
    pub nwritten: usize,
    pub ends: [Ends; BLOCKS],
    /// How many blocks, in the graph's order, have both lists whole.
    pub nblocks: usize,
}

impl Lists {
    pub fn clear(&mut self)
        requires { ListsSized self.old }
        ensures { ((n m : ℕ) → ListsOk self.new n m) × (self.new.nblocks ≡ 0) }
    {
        self.nread = 0;
        self.nwritten = 0;
        self.nblocks = 0;
    }

    pub fn push_read(&mut self, number: u32)
        requires { (n : ℕ) × (m : ℕ) × ListsOk self.old n m × (number < m) }
        ensures {
            ((n m : ℕ) → ListsOk self.old n m → number < m → ListsOk self.new n m)
            × (self.new.nblocks ≡ self.old.nblocks)
        }
    {
        if self.nread < INSTS {
            self.read[self.nread] = number;
            self.nread += 1;
        }
    }

    pub fn push_written(&mut self, reg: Reg)
        requires { (n : ℕ) × (m : ℕ) × ListsOk self.old n m × (reg.id < n) }
        ensures {
            ((n m : ℕ) → ListsOk self.old n m → reg.id < n → ListsOk self.new n m)
            × (self.new.nblocks ≡ self.old.nblocks)
        }
    {
        if self.nwritten < INSTS {
            self.written[self.nwritten] = reg;
            self.nwritten += 1;
        }
    }

    /// Ends the lists of the next block. Once a table is full, no list is whole.
    pub fn end_block(&mut self)
        requires { ((n : ℕ) × (m : ℕ) × ListsOk self.old n m) × (self.old.nblocks < BLOCKS) }
        ensures {
            ((n m : ℕ) → ListsOk self.old n m → ListsOk self.new n m)
            × (self.new.nblocks ≤ self.old.nblocks + 1)
        }
    {
        if self.nread < INSTS && self.nwritten < INSTS {
            self.ends[self.nblocks] = Ends {
                read: self.nread as u32,
                written: self.nwritten as u32,
            };
            self.nblocks += 1;
        }
    }

    /// The ends of the lists before those of the nth block.
    pub fn start_of(&self, nth: usize) -> Ends
        requires { ((n : ℕ) × (m : ℕ) × ListsOk self.now n m) × (nth < self.now.nblocks) }
    {
        if nth == 0 {
            return Ends {
                read: 0,
                written: 0,
            };
        }
        self.ends[nth - 1]
    }

    pub fn end_of(&self, nth: usize) -> Ends
        requires { ((n : ℕ) × (m : ℕ) × ListsOk self.now n m) × (nth < self.now.nblocks) }
        ensures { (result.read ≤ self.now.nread) × (result.written ≤ self.now.nwritten) }
    {
        self.ends[nth]
    }
}
