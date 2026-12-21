// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is assembled.

ghost { from Rattle.o3_bytes.specs.Lines use item_of };
ghost { from Rattle.o3_emit.specs.Internal use line_of };

use machine::Reg;
use object::Symbol;
use x64::{Cond, Inst, Rel};
use x64_asm::Item;

/// What a line's last four bytes are the distance to.
#[derive(Clone, Copy)]
pub enum Referent {
    Symbol(Symbol),
    Pool,
}

#[derive(Clone, Copy)]
pub enum Line {
    Item(Item),
    CallTo(Referent),
    JumpTo(Referent),
    BranchTo(Cond, Referent),
    AddressOf(Reg, Referent),
}

impl Line {
    pub fn item(self) -> Item
        ensures { result ≡ item_of (line_of self) }
    {
        let near = Rel::Near { by: 0 };
        let inst = match self {
            Line::Item(item) => return item,
            Line::CallTo(_) => Inst::Call { by: 0 },
            Line::JumpTo(_) => Inst::Jmp { to: near },
            Line::BranchTo(cond, _) => Inst::Jcc { cond, to: near },
            Line::AddressOf(dst, _) => Inst::LeaRip { dst, disp: 0 },
        };
        Item::Inst { inst }
    }
}
