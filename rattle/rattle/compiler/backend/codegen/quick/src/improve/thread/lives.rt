// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Up to where each value is read.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed };
ghost { from Rattle.flat.specs.Threading use AreFound, IsReadAt, last_of };

use crate::builder::Builder;
use crate::improve::decide::third;
use crate::table::Table;
use flat_ir::*;

#[derive(Drop)]
pub struct Lives {
    last_reads: Table<u32>,
    /// The latest `Loop` up to each position.
    loops: Table<u32>,
}

impl Lives {
    pub fn new() -> Lives {
        Lives {
            last_reads: Table::new(),
            loops: Table::new(),
        }
    }

    pub fn find(&mut self, b: &Builder)
        requires { IsIndexed b.now }
        ensures { AreFound b.now self.new }
    {
        self.last_reads.fill(b.position(), 0);
        self.loops.clear();
        let mut latest = 0;
        for position in 0..b.position() {
            let op = b.at(position);
            note(&mut self.last_reads, op.a, position);
            note(&mut self.last_reads, op.b, position);
            note(&mut self.last_reads, third(op), position);
            latest = if op.kind == Kind::Loop {
                position
            } else {
                latest
            };
            self.loops.push(latest);
        }
    }

    /// Zero if a loop starts while the value is in use, since it may then be read again.
    #[inline(always)]
    pub fn last(&self, _b: &Builder, value: Value) -> u32
        requires { AreFound _b.now self.now × (0 < value) × (value < length _b.now.ops) }
        ensures { (result ≡ last_of self.now value) × (result < length _b.now.ops) }
    {
        let last = self.last_reads.item(value).max(value);
        if self.loops.item(last) <= value {
            last
        } else {
            0
        }
    }
}

#[inline(always)]
fn note(last_reads: &mut Table<u32>, value: Value, position: u32)
    requires { value < length last_reads.old }
    ensures { IsReadAt last_reads.old last_reads.new value position }
{
    last_reads.put(value, position);
}
