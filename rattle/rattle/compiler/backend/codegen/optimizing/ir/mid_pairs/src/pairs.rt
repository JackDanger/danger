// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What two instructions read and write, side by side.

ghost { from Rattle.mid_pairs.specs.Views use Fresh, PairAdded, PairRoom, WroteBoth };

use mid::{Operand, Reg};

#[derive(Clone, Copy)]
pub struct Operands {
    pub source: Operand,
    pub target: Operand,
}

#[derive(Drop)]
pub enum Written {
    Nothing,
    Both { source: Reg, target: Reg },
}

/// Where `alike` holds, the two instructions are the same except for what they read and write.
#[derive(Drop)]
pub struct Pairs {
    pub alike: bool,
    pub reads: [Operands; 6],
    pub nreads: usize,
    pub write: Written,
}

const ZERO: Operand = Operand::Imm { bits: 0 };

impl Pairs {
    pub fn new() -> Pairs
        ensures { Fresh result }
    {
        Pairs {
            alike: false,
            reads: [Operands {
                source: ZERO,
                target: ZERO,
            }; 6],
            nreads: 0,
            write: Written::Nothing,
        }
    }

    pub fn read(&mut self, source: Operand, target: Operand)
        requires { PairRoom self.old 1 }
        ensures { PairAdded self.old self.new source target }
    {
        self.reads[self.nreads] = Operands { source, target };
        self.nreads += 1;
    }

    pub fn write(&mut self, source: Reg, target: Reg)
        ensures { WroteBoth self.old self.new source target }
    {
        self.write = Written::Both { source, target };
    }
}
