// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making tables before `main`, and putting them in the statics that hold them.

ghost { from Rattle.assembler.specs.Assembler use Appends };
ghost { from Rattle.assembler.specs.Labels use SettlesWithin };
ghost { use Rattle.runtime.specs.Routines as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::at;
use assembler::Instruction::{Mov, Store};
use assembler::Register::{Rcx, Rdi, Rsi};
use assembler::RelativeOp::{Call, LoadAddress};
use assembler::Source::Mem;
use assembler::{Assembler, Width};
use base::ItemId;
use limits::{MAX_OFFSET, MAX_STATIC_TABLES};
use object::{Declaration, Runtime, Symbol};
use std::marker::Model;

/// The table runtime's routine that runs a recipe.
const START: u8 = 0;

/// A word of a static that gets a table's address, from a slot of the static's own globals.
#[derive(Drop)]
pub struct Hole {
    id: ItemId,
    offset: u32,
    slot: u32,

    ghost fits: { (offset < 2 ^ 31) × (slot < 2 ^ 31) },
}

impl Model for Hole {
    ghost Value = { spec.Hole };

    ghost Hole = {
        λ id offset slot. record { id = id; offset = offset; slot = slot }
    };
}

impl Hole {
    /// Both offsets are in bytes. Fails if an instruction can't hold them.
    pub fn new(id: ItemId, offset: u64, slot: u64) -> Option<Self>
        ensures { IfSome result λ it. it ≡ record { id = id; offset = offset; slot = slot } }
    {
        if offset > MAX_OFFSET as u64 || slot > MAX_OFFSET as u64 {
            return None;
        }
        Some(Hole {
            id,
            offset: offset as u32,
            slot: slot as u32,
        })
    }

    pub fn id(&self) -> ItemId
        ensures { result ≡ self.now.id }
    {
        self.id
    }

    fn is_same(&self, other: &Hole) -> bool {
        self.id == other.id && self.offset == other.offset && self.slot == other.slot
    }

    fn fill(&self, asm: &mut Assembler)
        ensures appends { Appends asm.old asm.new (spec.FillsHole self.now) }
        ensures settles { SettlesWithin asm.old asm.new 64 }
    {
        let (id, offset, slot) = (self.id, self.offset as i32, self.slot as i32);
        asm.refer(LoadAddress(Rsi), Symbol::Shortcut(id));
        asm.emit(Mov(Rcx, Mem(at(Rsi, slot))));
        asm.refer(LoadAddress(Rdi), Symbol::Static(id));
        asm.emit(Store(Width::Bits64, at(Rdi, offset), Rcx));
    }
}

/// The tables to make before `main`.
#[derive(Drop)]
pub struct Fills {
    /// The items whose recipes to run, in order.
    pub ids: Vec<ItemId>,
    pub holes: Vec<Hole>,
    /// The symbols that these refer to.
    pub imports: Vec<Declaration>,
}

impl Fills {
    pub fn new() -> Self
        ensures { spec.AreFew result.ids result.holes }
    {
        Fills {
            ids: Vec::new(),
            holes: Vec::new(),
            imports: Vec::new(),
        }
    }

    pub fn is_short(&self) -> bool
        ensures { IsTrue result → spec.AreFew self.now.ids self.now.holes }
    {
        self.ids.len() <= MAX_STATIC_TABLES && self.holes.len() <= MAX_STATIC_TABLES
    }

    pub fn is_same(&self, other: &Fills) -> bool {
        self.ids == other.ids
            && self.holes.len() == other.holes.len()
            && self
                .holes
                .iter()
                .zip(&other.holes)
                .all(|(a, b)| a.is_same(b))
            && self.imports.len() == other.imports.len()
            && self
                .imports
                .iter()
                .zip(&other.imports)
                .all(|(a, b)| a.matches(b))
    }

    pub(crate) fn make_tables(&self, asm: &mut Assembler)
        requires { spec.AreFew self.now.ids self.now.holes }
        ensures appends {
            Appends asm.old asm.new (spec.FillsTables self.now.ids self.now.holes)
        }
        ensures settles { SettlesWithin asm.old asm.new (2 ^ 30) }
    {
        start_all(asm, self.ids.as_slice());
        fill_all(asm, self.holes.as_slice());
    }
}

fn start_all(asm: &mut Assembler, ids: &[ItemId])
    ensures appends { Appends asm.old asm.new (spec.StartsItems ids.now) }
    ensures settles { SettlesWithin asm.old asm.new (64 * length ids.now) }
{
    for id in ids {
        start(asm, *id);
    }
}

fn start(asm: &mut Assembler, id: ItemId)
    ensures appends { Appends asm.old asm.new (spec.StartsItem id) }
    ensures settles { SettlesWithin asm.old asm.new 64 }
{
    asm.refer(LoadAddress(Rsi), Symbol::Shortcut(id));
    asm.refer(LoadAddress(Rdi), Symbol::Recipe(id));
    asm.refer(Call, Symbol::Runtime(Runtime::Table(START)));
}

fn fill_all(asm: &mut Assembler, holes: &[Hole])
    ensures appends { Appends asm.old asm.new (spec.FillsHoles holes.now) }
    ensures settles { SettlesWithin asm.old asm.new (64 * length holes.now) }
{
    for hole in holes {
        hole.fill(asm);
    }
}
