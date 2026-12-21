// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Buffers that are reused from one function to the next.

ghost { from Rattle.assembler.specs.Assembler use empty };

use crate::frame::Home;
use crate::scopes::Scopes;
use assembler::Assembler;
use recipes::Slots;

#[derive(Drop)]
pub struct Scratch {
    buffers: Option<Buffers>,
    slots: Option<Slots>,
}

#[derive(Drop)]
pub(crate) struct Buffers {
    pub(crate) body: Assembler,
    pub(crate) prologue: Assembler,
    pub(crate) homes: Vec<Home>,
    pub(crate) scopes: Scopes,
}

impl Scratch {
    pub fn new() -> Scratch {
        Scratch {
            buffers: None,
            slots: None,
        }
    }

    /// Keeps these for the next function.
    pub fn recycle(&mut self, slots: Slots) {
        self.slots = Some(slots);
    }

    pub(crate) fn take_slots(&mut self) -> Slots {
        match self.slots.take() {
            Some(slots) => slots,
            None => Slots::new(),
        }
    }

    /// Empty buffers, which `put_back` keeps for next time.
    pub(crate) fn take(&mut self) -> Buffers
        ensures { (result.body ≡ empty) × (result.prologue ≡ empty) × (result.scopes ≡ ([], [])) }
    {
        let Some(mut buffers) = self.buffers.take() else {
            return Buffers {
                body: Assembler::new(),
                prologue: Assembler::new(),
                homes: Vec::new(),
                scopes: Scopes::new(),
            };
        };

        buffers.body.clear();
        buffers.prologue.clear();
        buffers.homes.clear();
        buffers.scopes.clear();
        buffers
    }

    pub(crate) fn put_back(&mut self, buffers: Buffers) {
        self.buffers = Some(buffers);
    }
}
