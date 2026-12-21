// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers for the values that registers and a few slots hold at a point of a block.

use crate::vregs;
use crate::vregs::Files;
use low_func::regs::Locs;
use wide_low::Loc;

/// How many words of the stack are remembered.
const CELLS: usize = 16;

/// A location as a register's bit in a set, or as a key for a place on the stack.
#[derive(Clone, Copy, PartialEq)]
pub enum Place {
    Register { bit: u32 },
    Gpr { n: u32 },
    Xmm { n: u32 },
    In { nth: u32 },
    Out { nth: u32 },
    /// No location: the key that gives a constant the number of its value.
    Number { value: u64 },
}

fn place_of(files: Files, loc: Loc) -> Place {
    match loc {
        Loc::Gpr { reg } if reg.n < files.first => Place::Register { bit: reg.n % 32 },
        Loc::Xmm { xmm } if xmm.n < files.first => Place::Register {
            bit: 32 + xmm.n % 32,
        },
        Loc::Gpr { reg } => Place::Gpr { n: reg.n },
        Loc::Xmm { xmm } => Place::Xmm { n: xmm.n },
        Loc::In { nth } => Place::In { nth },
        Loc::Out { nth } => Place::Out { nth },
    }
}

/// The register as a set of one, or the empty set for a place on the stack.
pub fn set_of(files: Files, loc: Loc) -> u64 {
    match place_of(files, loc) {
        Place::Register { bit } => 1 << (bit % 64),
        Place::Gpr { .. }
        | Place::Xmm { .. }
        | Place::In { .. }
        | Place::Out { .. }
        | Place::Number { .. } => 0,
    }
}

/// One of the first 64 slots of a kind, as a set of one, or else the empty set.
fn slot_set(files: Files, n: u32) -> u64 {
    let nth = n.wrapping_sub(files.first);
    if nth < 64 { 1 << nth } else { 0 }
}

/// Sets of registers, of slots for words and of slots for vectors.
#[derive(Clone, Copy)]
pub struct Places {
    pub registers: u64,
    pub words: u64,
    pub vectors: u64,
}

pub const NO_PLACE: Places = Places {
    registers: 0,
    words: 0,
    vectors: 0,
};

impl Places {
    pub fn add(&mut self, files: Files, loc: Loc) {
        match place_of(files, loc) {
            Place::Register { bit } => self.registers |= 1 << (bit % 64),
            Place::Gpr { n } => self.words |= slot_set(files, n),
            Place::Xmm { n } => self.vectors |= slot_set(files, n),
            Place::In { .. } | Place::Out { .. } | Place::Number { .. } => {}
        }
    }
}

#[derive(Clone, Copy)]
pub struct Cell {
    pub place: Option<Place>,
    pub value: u64,
}

const EMPTY: Cell = Cell {
    place: None,
    value: 0,
};

#[derive(Drop)]
pub struct Values {
    /// The last number given.
    pub last: u64,
    /// The registers that have a number. Any other holds a value of its own.
    pub known: u64,
    pub registers: [u64; 64],
    /// For each register, the first one that took its value. A row counts only while both hold it.
    pub firsts: [u32; 64],
    /// The cells in use, as a set.
    pub filled: u64,
    pub cells: [Cell; CELLS],
    /// The cell that was filled last.
    pub turn: usize,
}

impl Values {
    fn fresh(&mut self) -> u64 {
        self.last = self.last.wrapping_add(1);
        self.last
    }

    /// Starts a block, where nothing is known.
    pub fn start(&mut self) {
        self.known = 0;
        self.filled = 0;
    }

    fn cell_of(&self, place: Place) -> Option<usize> {
        let mut rest = self.filled;
        while rest != 0 {
            let k = u64::trailing_zeros(rest) as usize % CELLS;
            rest &= rest - 1;
            if self.cells[k].place == Some(place) {
                return Some(k);
            }
        }
        None
    }

    /// A place with no cell takes the oldest.
    fn store(&mut self, place: Place, value: u64) {
        let k = match self.cell_of(place) {
            Some(k) => k,
            None => {
                self.turn = (self.turn % CELLS + 1) % CELLS;
                self.turn
            }
        };
        self.filled |= 1 << (k % CELLS);
        self.cells[k % CELLS] = Cell {
            place: Some(place),
            value,
        };
    }

    fn get(&mut self, place: Place) -> u64 {
        if let Place::Register { bit } = place {
            if self.known >> (bit % 64) & 1 == 0 {
                let value = self.fresh();
                self.set(place, value, place);
            }
            return self.registers[bit as usize % 64];
        }
        if let Some(k) = self.cell_of(place) {
            return self.cells[k % CELLS].value;
        }
        let value = self.fresh();
        self.store(place, value);
        value
    }

    /// `to` takes the value, which it has from `from`.
    fn set(&mut self, to: Place, value: u64, from: Place) {
        let Place::Register { bit } = to else {
            return self.store(to, value);
        };
        let first = match from {
            Place::Register { bit: source } => source,
            _ => bit,
        };
        self.known |= 1 << (bit % 64);
        self.registers[bit as usize % 64] = value;
        self.firsts[bit as usize % 64] = first;
    }

    /// The registers of the set that hold the value.
    fn holders(&self, set: u64, value: u64) -> u64 {
        let mut found = 0;
        let mut rest = set & self.known;
        while rest != 0 {
            let bit = u64::trailing_zeros(rest) % 64;
            rest &= rest - 1;
            if self.registers[bit as usize] == value {
                found |= 1 << bit;
            }
        }
        found
    }

    /// The first register that holds what the location holds, unless that is the location.
    pub fn first_holder(&mut self, files: Files, loc: Loc) -> Option<Loc> {
        let at = place_of(files, loc);
        let value = self.get(at);
        let asked = match at {
            Place::Register { bit } => 1 << (self.firsts[bit as usize % 64] % 64),
            _ => files.all,
        };
        let found = self.holders(asked & !files.reserved, value);
        if found == 0 {
            return None;
        }
        let bit = u64::trailing_zeros(found);
        if at == (Place::Register { bit }) {
            None
        } else {
            Some(vregs::register(bit))
        }
    }

    /// A move. Returns where to read from, or nothing if `dst` holds the value already.
    pub fn copy(&mut self, files: Files, dst: Loc, src: Loc) -> Option<Loc> {
        let value = self.get(place_of(files, src));
        if self.get(place_of(files, dst)) == value {
            return None;
        }
        let from = self.first_holder(files, src).unwrap_or(src);
        self.set(place_of(files, dst), value, place_of(files, from));
        Some(from)
    }

    /// The location takes a value that nothing else holds.
    fn write(&mut self, files: Files, loc: Loc) {
        let to = place_of(files, loc);
        if let Place::Register { bit } = to {
            self.known &= !(1 << (bit % 64));
        } else {
            let value = self.fresh();
            self.store(to, value);
        }
    }

    /// A constant is set. Returns whether `dst` holds it already. A register that held it before
    /// counts as the first.
    pub fn set_number(&mut self, files: Files, dst: Loc, value: u64) -> bool {
        let to = place_of(files, dst);
        let number = self.get(Place::Number { value });
        if self.get(to) == number {
            return true;
        }
        let found = self.holders(files.all & !files.reserved, number);
        let from = if found == 0 {
            to
        } else {
            Place::Register {
                bit: u64::trailing_zeros(found),
            }
        };
        self.set(to, number, from);
        false
    }

    pub fn write_all(&mut self, files: Files, locs: &Locs)
        requires { locs.now.len ≤ 272 }
    {
        for k in 0..locs.len {
            self.write(files, locs.locs[k]);
        }
    }

    /// A callee keeps some registers, and may write the words of its arguments.
    pub fn call(&mut self, files: Files) {
        self.known &= !(files.all & !files.kept);
        let mut rest = self.filled;
        while rest != 0 {
            let k = u64::trailing_zeros(rest) as usize % CELLS;
            rest &= rest - 1;
            if let Some(Place::Out { .. }) = self.cells[k].place {
                self.cells[k] = EMPTY;
                self.filled &= !(1 << k);
            }
        }
    }
}

/// Whether the list has the location.
pub fn lists(files: Files, locs: &Locs, loc: Loc) -> bool
    requires { locs.now.len ≤ 272 }
{
    for k in 0..locs.len {
        if place_of(files, locs.locs[k]) == place_of(files, loc) {
            return true;
        }
    }
    false
}
