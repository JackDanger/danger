// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block as its lines and what they read.

use check_reshape::is_nop;
use ids::{Class, FnId};
use machine::Width;
use mid::{Addr, BLOCKS, Base, Func, INSTS, Index, Inst, LISTS, Operand, REGS, Reg, Term};

/// The most lines of such a block but for its moves, and the most words that they read.
pub const LINES: usize = 12;

pub const WORDS: usize = 12;

/// The most rows of such a block.
const ROWS: usize = 24;

/// What a line reads.
#[derive(Clone, Copy)]
pub enum Word {
    Number { bits: u64 },
    /// What the line at this place among the block's lines wrote.
    Made { by: u32 },
    /// What another block wrote.
    Outer { reg: Reg },
}

impl Word {
    pub fn bits(self) -> u64 {
        match self {
            Word::Number { bits } => bits,
            Word::Made { .. } | Word::Outer { .. } => 0,
        }
    }

    fn is_like(self, other: Word) -> bool {
        match (self, other) {
            (Word::Number { .. }, Word::Number { .. }) => true,
            (Word::Made { by }, Word::Made { by: other }) => by == other,
            (Word::Outer { reg }, Word::Outer { reg: other }) => reg.id == other.id,
            _ => false,
        }
    }
}

const ZERO: Word = Word::Number { bits: 0 };

/// A line, without what it reads and writes. Each place is in the area.
#[derive(Clone, Copy)]
pub enum Line {
    Symbol { at: u32 },
    Local { disp: i32 },
    Store { w: Width, disp: i32 },
    Call { callee: FnId },
}

impl Line {
    fn number(self) -> u32 {
        match self {
            Line::Symbol { at } => at,
            Line::Local { disp } => disp.unsigned_abs(),
            Line::Store { disp, .. } => disp.unsigned_abs(),
            Line::Call { callee } => callee.id,
        }
    }

    fn is_like(self, other: Line) -> bool {
        match (self, other) {
            (Line::Symbol { at }, Line::Symbol { at: other }) => at == other,
            (Line::Local { disp }, Line::Local { disp: other }) => disp == other,
            (Line::Store { w, disp }, Line::Store { w: x, disp: other }) => w == x && disp == other,
            (Line::Call { callee }, Line::Call { callee: other }) => callee.id == other.id,
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Shape {
    pub lines: [Line; LINES],
    pub nlines: usize,
    pub words: [Word; WORDS],
    pub nwords: usize,
}

/// What the registers hold that the block has written so far, the latest last.
#[derive(Drop)]
struct Written {
    regs: [Reg; ROWS],
    words: [Word; ROWS],
    len: usize,
}

impl Written {
    fn set(&mut self, dst: Reg, word: Word) {
        if self.len < ROWS {
            self.regs[self.len] = dst;
            self.words[self.len] = word;
            self.len += 1;
        }
    }

    fn get(&self, a: Operand) -> Word {
        let wanted = match a {
            Operand::Imm { bits } => return Word::Number { bits },
            Operand::Reg { reg } => reg,
        };
        let mut found = Word::Outer { reg: wanted };
        for k in 0..self.len {
            if self.regs[k % ROWS].id == wanted.id {
                found = self.words[k % ROWS];
            }
        }
        found
    }

    /// Whether all are general registers that no other block reads.
    fn are_local(&self, f: &Func, crosses: &[bool; REGS]) -> bool {
        for k in 0..self.len {
            let row = self.regs[k % ROWS].id as usize % REGS;
            if crosses[row] || f.classes[row] != Class::Int {
                return false;
            }
        }
        true
    }
}

fn in_area(addr: Addr) -> Option<i32> {
    match (addr.base, addr.index) {
        (Base::Area, Index::None) => Some(addr.disp),
        _ => None,
    }
}

impl Shape {
    /// Gives what the line makes.
    fn add_line(&mut self, line: Line) -> Option<Word> {
        if self.nlines >= LINES {
            return None;
        }
        let by = self.nlines as u32;
        self.lines[self.nlines] = line;
        self.nlines += 1;
        Some(Word::Made { by })
    }

    fn add_word(&mut self, word: Word) -> Option<()> {
        if self.nwords >= WORDS {
            return None;
        }
        self.words[self.nwords] = word;
        self.nwords += 1;
        Some(())
    }

    fn take(&mut self, f: &Func, written: &mut Written, inst: Inst) -> Option<()> {
        match inst {
            Inst::Nop => {}
            Inst::Move { dst, src } => written.set(dst, written.get(src)),
            Inst::Address { dst, at } => written.set(dst, self.add_line(Line::Symbol { at })?),
            Inst::Lea { dst, addr } => {
                let disp = in_area(addr)?;
                written.set(dst, self.add_line(Line::Local { disp })?);
            }
            Inst::Store { w, addr, src } => {
                let disp = in_area(addr)?;
                self.add_line(Line::Store { w, disp })?;
                self.add_word(written.get(src))?;
            }
            Inst::Call {
                callee,
                args,
                results,
            } if results.len == 0 => {
                self.add_line(Line::Call { callee })?;
                for k in 0..args.len {
                    let row = (args.first as usize + k as usize) % LISTS;
                    self.add_word(written.get(f.operands[row]))?;
                }
            }
            _ => return None,
        }
        Some(())
    }

    /// The shape of block `b`, if its one call is its last line and it is stuck there, and it writes no
    /// register that another block reads.
    pub fn of(f: &Func, crosses: &[bool; REGS], b: usize) -> Option<Shape> {
        if b == 0 || b >= f.nblocks {
            return None;
        }
        let block = f.blocks[b % BLOCKS];
        if !matches!(block.term, Term::Stuck) || block.insts.len as usize > ROWS {
            return None;
        }
        let mut shape = Shape {
            lines: [Line::Symbol { at: 0 }; LINES],
            nlines: 0,
            words: [ZERO; WORDS],
            nwords: 0,
        };
        let mut written = Written {
            regs: [Reg { id: 0 }; ROWS],
            words: [ZERO; ROWS],
            len: 0,
        };
        let mut called = false;
        for k in 0..block.insts.len {
            let inst = f.insts[block.insts.first.wrapping_add(k) as usize % INSTS];
            if called && !is_nop(&inst) {
                return None;
            }
            called |= matches!(inst, Inst::Call { .. });
            shape.take(f, &mut written, inst)?;
        }
        if called && written.are_local(f, crosses) {
            Some(shape)
        } else {
            None
        }
    }

    pub fn hash(&self) -> u64 {
        let mut hash = self.nwords as u64;
        for k in 0..self.nlines {
            let number = self.lines[k % LINES].number() as u64;
            hash = hash.wrapping_mul(31).wrapping_add(number);
        }
        hash
    }

    /// Whether the two differ in numbers alone.
    pub fn is_like(&self, other: &Shape) -> bool {
        if self.nlines != other.nlines || self.nwords != other.nwords {
            return false;
        }
        for k in 0..self.nlines {
            if !self.lines[k % LINES].is_like(other.lines[k % LINES]) {
                return false;
            }
        }
        for k in 0..self.nwords {
            if !self.words[k % WORDS].is_like(other.words[k % WORDS]) {
                return false;
            }
        }
        true
    }
}
