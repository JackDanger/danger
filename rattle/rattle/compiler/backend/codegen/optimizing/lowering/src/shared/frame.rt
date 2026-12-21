// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The buffers and storage whose size is known only at run time.
//!
//! Mid's own frame has a fixed size, so `wrapper` sets these aside and passes a list that says where.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.o3_tracking.specs.Shared.Open use FindsBuffer };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Acting use taken_by };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, HasAddress, HasRegister, HoldsFrame, IsSet as IsSet_, Knows, Makes, Stays
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Frames use
    FindsStorage, Lowers, LowersAll, PointsToStorage, ReadsList
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use IsOpenLocal, SameBorrowing };
ghost { from Rattle.to_mid.specs.Internal.Shared.Steps use Addresses };
ghost { from Rattle.to_mid.specs.Internal.Shared.Wrapping use sets_nothing_aside };
ghost { from RattleLemmas.Tests use IsTrue };

use super::buffers::Buffers;
use super::wrapper::{Chain, STORAGE_OFFSET, buffer_offset};
use super::{Shared, place};
use crate::builder::{Builder, Word, number, word};
use crate::function::Lowering;
use crate::generic;
use crate::place::address;
use mid::{Addr, BinOp, Reg};
use mir::{Local, TermIndex};
use tables::SIZE;

#[derive(Drop)]
pub struct Frame {
    /// The list's address. If nothing is set aside, there is no wrapper and this is the descriptor.
    pub pointer: Reg,
    pub buffers: Buffers,
    pub chains: Vec<Chain>,
}

impl Frame {
    pub fn new(pointer: Reg, buffers: Buffers, chains: Vec<Chain>) -> Frame
        ensures {
            (result.pointer ≡ pointer) × (result.chains ≡ chains) × (result.buffers ≡ buffers)
        }
    {
        Frame {
            pointer,
            buffers,
            chains,
        }
    }

    pub fn is_empty(&self) -> bool
        ensures value { result ≡ sets_nothing_aside self.now }
        ensures empty {
            IsTrue result → (self.now.buffers.owners ≡ []) × (self.now.chains ≡ [])
        }
    {
        self.buffers.owners.is_empty() && self.chains.is_empty()
    }
}

pub(super) fn listed<level l>(out: &mut Builder, frame: &Frame, offset: i32) -> Word
where
    l >= 1,
    logic l
    requires { HasRegister out.old frame.now.pointer }
    ensures value { ReadsList out.old out.new frame.now offset result }
    ensures exists { Makes out.old out.new result }
{
    out.load_word(word(frame.pointer), offset)
}

pub(super) fn buffer<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, local: Local) -> Addr
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (suc local) }
    requires open { IsOpenLocal pass.old shared.old local }
    ensures value {
        Addresses pass.old pass.new shared.old shared.new result
          λ it _ from to. FindsBuffer it (taken_by pass.old.out) from to local result
    }
    ensures exists {
        Stays pass.old pass.new × HasAddress pass.new.out result × HoldsFrame pass.new shared.new
    }
    ensures same { SameBorrowing shared.old shared.new }
{
    let Some(term) = shared.frame.buffers.open_term(local) else {
        unreachable!()
    };
    let position = shared.frame.buffers.take(local, term);
    let pointer = listed(&mut pass.out, &shared.frame, buffer_offset(position));
    address::at(&mut pass.out, pointer)
}

/// Storage of open types is a stack, which the wrapper made deep enough. The chain has this storage
/// first, and then those that enclose it.
pub(super) fn allocate_storage<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    pointer: Local,
    chain: &[TermIndex],
)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HoldsFrame pass.old shared.now × Knows pass.old (suc pointer) }
    ensures value { PointsToStorage pass.old pass.new shared.now pointer chain.now }
    ensures exists { Stays pass.old pass.new }
{
    let start = storage_start(pass, shared, chain);
    pass.set_word(pointer, start);
}

fn storage_start<level l>(pass: &mut Lowering<'_>, shared: &Shared, chain: &[TermIndex]) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HoldsFrame pass.old shared.now }
    ensures value { FindsStorage pass.old pass.new shared.now chain.now result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let top = listed(&mut pass.out, &shared.frame, STORAGE_OFFSET);
    lower_all(pass, shared, top, chain)
}

/// From the outermost storage inward.
fn lower_all<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    top: Word,
    chain: &[TermIndex],
) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HoldsFrame pass.old shared.now × Has pass.old.out top }
    ensures value { LowersAll pass.old pass.new shared.now top chain.now result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let mut end = top;
    for index in (0..chain.len()).rev() {
        let table = place::lay_out(pass, chain[index]);
        end = lower(&mut pass.out, end, table);
    }
    end
}

/// As `wrapper::lower` does.
fn lower<level l>(out: &mut Builder, end: Word, table: Word) -> Word
where
    l >= 1,
    logic l
    requires { Has out.old end × Has out.old table }
    ensures value { Lowers out.old out.new end table result }
    ensures exists { Makes out.old out.new result }
{
    let size = out.load_word(table, SIZE);
    let align = generic::align_in(out, table);
    let lowest = out.whole(BinOp::Sub, end, size);
    let mask = out.whole(BinOp::Sub, number(0), align);
    out.whole(BinOp::And, lowest, mask)
}
