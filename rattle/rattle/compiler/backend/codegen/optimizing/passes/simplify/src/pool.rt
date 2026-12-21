// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A move of a constant to a vector register becomes a load, where the constant is among the words
//! that the caller lays at symbol 0.

ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.Grown use Sized, push_row };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Marks use row_at };
ghost { from Rattle.simplify.specs.Bounds.Lent use ScratchSized };
ghost {
  from Rattle.simplify.specs.Pooling use
    Agrees, Closed, Grows, Handed, High, Imaged, Loaded, Open, Takes, Wrote
};
ghost { from Rattle.simplify_theory.specs.Pooled use Pooled, load_of };

pub mod carry;

use crate::Scratch;
use crate::analyses::Analyses;
use crate::edit;
use carry::{Tables, Use};
use ids::{Class, Label, Run};
use machine::Width;
use mid::{Addr, Base, Func, INSTS, Index, Inst, Operand, REGS, Reg};
use mid_func::build;

/// The most numbers that are looked through.
pub const WORDS: usize = 8192;

/// Where the first number lies past the symbol.
pub const FIRST: u64 = 16;

/// The number that the row moves to a register of this class.
fn moved(f: &Func, row: u32, class: Class) -> Option<u64>
    requires { Sized f.now }
{
    let inst = f.insts[row as usize % INSTS];
    match inst {
        Inst::Move {
            dst,
            src: Operand::Imm { bits },
        } if f.classes[dst.id as usize % REGS] == class => Some(bits),
        _ => None,
    }
}

/// What a row, alone or with a neighbor, gives a vector register. A register is cleared with no
/// load.
#[derive(Clone, Copy)]
pub enum Wanted {
    Nothing,
    One { word: u64 },
    /// Both words, of which the row moves the low one or the high one.
    Two { low: u64, high: u64, is_high: bool },
}

fn two(low: Option<u64>, high: Option<u64>, is_high: bool) -> Wanted {
    match (low, high) {
        (Some(low), Some(high)) if low | high != 0 => Wanted::Two { low, high, is_high },
        _ => Wanted::Nothing,
    }
}

/// What the nth row of the run needs from those words.
pub fn wants(f: &Func, insts: Run, nth: u32) -> Wanted
    requires { Sized f.now }
{
    let row = insts.first.saturating_add(nth);
    if let Some(word) = moved(f, row, Class::Float) {
        return if word == 0 {
            Wanted::Nothing
        } else {
            Wanted::One { word }
        };
    }
    let low = moved(f, row, Class::Low);
    if low.is_some() && nth.saturating_add(1) < insts.len {
        return two(low, moved(f, row.saturating_add(1), Class::High), false);
    }
    let high = moved(f, row, Class::High);
    if high.is_some() && nth > 0 {
        return two(moved(f, row.saturating_sub(1), Class::Low), high, true);
    }
    Wanted::Nothing
}

pub fn find_one(numbers: &[u64], word: u64) -> Option<usize> {
    for k in 0..numbers.len().min(WORDS) {
        if numbers[k] == word {
            return Some(k);
        }
    }
    None
}

/// Two words start at an even row, which is a multiple of 16 bytes into the image.
pub fn find_two(numbers: &[u64], low: u64, high: u64) -> Option<usize>
    ensures { (k : ℕ) → result ≡ Option.some k → k + 1 < 8192 }
{
    for k in 0..numbers.len().min(WORDS) / 2 {
        if numbers[2 * k] == low && numbers[2 * k + 1] == high {
            return Some(2 * k);
        }
    }
    None
}

/// The row of the numbers that is thought to hold what the nth row moves.
fn place(f: &Func, numbers: &[u64], insts: Run, nth: u32) -> Option<usize>
    requires { Sized f.now }
{
    match wants(f, insts, nth) {
        Wanted::Nothing => None,
        Wanted::One { word } => find_one(numbers, word),
        Wanted::Two { low, high, is_high } => {
            Some(find_two(numbers, low, high)? + is_high as usize)
        }
    }
}

/// The register that the line gives the number in row k, if it does.
fn takes(numbers: &[u64], inst: Inst, k: usize) -> Option<Reg>
    ensures { Takes numbers.now inst k result }
{
    match inst {
        Inst::Move {
            dst,
            src: Operand::Imm { bits },
        } if k < numbers.len() && k < WORDS && numbers[k] == bits => Some(dst),
        _ => None,
    }
}

/// A register that holds the start of the image. It is `last` where that has to at the block's end.
fn image_in(out: &mut Func, held: Option<Reg>, last: Option<Reg>) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × (out.new.full ≡ false → Imaged held last out.old out.new result) }
{
    if let Some(image) = held {
        return image;
    }
    let dst = match last {
        Some(reg) => reg,
        None => build::fresh(out, Class::Int),
    };
    build::push(out, Inst::Address { dst, at: 0 });
    dst
}

fn load(out: &mut Func, image: Reg, dst: Reg, k: usize)
    requires { Sized out.old × (k < 8192) }
    ensures {
        Sized out.new
        × (out.new.full ≡ false
            → (out.new ≡ push_row out.old (load_of image dst k)) × (out.old.ninsts < INSTS))
    }
{
    let addr = Addr {
        base: Base::Reg { reg: image },
        index: Index::None,
        disp: (FIRST as usize + 8 * k) as i32,
    };
    let w = Width::W64;
    build::push(out, Inst::Load { w, dst, addr });
}

/// Gives dst the number in row k, and returns the register that holds the start of the image.
fn load_row(out: &mut Func, held: Option<Reg>, last: Option<Reg>, dst: Reg, k: usize) -> Reg
    requires { Sized out.old × (k < 8192) }
    ensures {
        Sized out.new × (out.new.full ≡ false → Loaded held last dst k out.old out.new result)
    }
{
    let image = image_in(out, held, last);
    load(out, image, dst, k);
    image
}

/// Copies the row, and returns the register that holds the start of the image after it.
fn copy_line(f: &Func, out: &mut Func, row: u32, held: Option<Reg>) -> Option<Reg>
    requires { Good f.now × (row < f.now.ninsts) × Sized out.old × Open f.now out.old }
    ensures {
        Sized out.new
        × (out.new.full ≡ false
            → (ns : List ℕ) → Wrote ns f.now out.old out.new (row_at f.now row) held result)
    }
{
    let inst = f.insts[row as usize];
    edit::copy_row(f, out, inst);
    match inst {
        Inst::Call { .. } => None,
        _ => held,
    }
}

/// Writes the nth row, and returns the register that holds the start of the image after it.
fn line(
    f: &Func,
    out: &mut Func,
    numbers: &[u64],
    insts: Run,
    nth: u32,
    held: Option<Reg>,
    last: Option<Reg>,
) -> Option<Reg>
    requires {
        Good f.now
        × Within_ insts f.now.ninsts
        × (nth < insts.len)
        × Sized out.old
        × Open f.now out.old
        × High f.now last
    }
    ensures {
        Sized out.new
        × (out.new.full ≡ false
            → Wrote numbers.now f.now out.old out.new
                (row_at f.now (insts.first + nth))
                held result)
    }
{
    let row = insts.first + nth;
    if let Some(k) = place(f, numbers, insts, nth) {
        if let Some(dst) = takes(numbers, f.insts[row as usize], k) {
            return Some(load_row(out, held, last, dst, k));
        }
    }
    copy_line(f, out, row, held)
}

/// Has `last` hold the start of the image.
fn hand_on(out: &mut Func, held: Option<Reg>, last: Option<Reg>)
    requires { Sized out.old }
    ensures { Sized out.new × (out.new.full ≡ false → Handed held last out.old out.new) }
{
    let Some(dst) = last else {
        return;
    };
    if !carry::serves(held, last) {
        build::push(out, Inst::Address { dst, at: 0 });
    }
}

/// `first` holds the start of the image where the block starts, and `last` has to where it ends.
fn block(f: &Func, out: &mut Func, numbers: &[u64], b: Label, first: Option<Reg>, last: Option<Reg>)
    requires {
        Good f.now × (b.id < f.now.nblocks) × Sized out.old × Open f.now out.old × High f.now last
    }
    ensures {
        Sized out.new
        × (out.new.full ≡ false → Closed numbers.now f.now first last out.old out.new b.id)
    }
{
    let insts = f.blocks[b.id as usize].insts;
    let mut held = first;
    build::start(out, b);
    for nth in 0..insts.len {
        held = line(f, out, numbers, insts, nth, held, last);
    }
    hand_on(out, held, last);
    let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
    build::end(out, b, term);
}

fn use_in(f: &Func, insts: Run) -> Use
    requires { Sized f.now }
{
    let mut own = carry::UNUSED;
    for nth in 0..insts.len {
        let row = insts.first.saturating_add(nth) as usize;
        if let Inst::Call { .. } = f.insts[row % INSTS] {
            own.calls = true;
            own.late = false;
        } else if !matches!(wants(f, insts, nth), Wanted::Nothing) {
            own.early |= !own.calls;
            own.late = true;
        }
    }
    own
}

fn add_registers(out: &mut Func, count: u32)
    requires { Sized out.old }
    ensures { Sized out.new × (out.new.full ≡ false → Grows out.old out.new) }
{
    for nth in 0..count {
        build::fresh(out, Class::Int);
    }
}

/// The two lists say what holds the start of the image where each block starts and ends.
fn write_by(
    f: &Func,
    out: &mut Func,
    numbers: &[u64],
    enters: &[Option<Reg>],
    leaves: &[Option<Reg>],
    registers: u32,
)
    requires { Good f.now × Sized out.old × Agrees f.now enters.now leaves.now }
    ensures {
        Sized out.new × (out.new.full ≡ false → Pooled numbers.now (graph f.now) (graph out.new))
    }
{
    edit::begin(f, out);
    edit::name_blocks(f, out);
    add_registers(out, registers);
    for b in 0..f.nblocks {
        let (first, last) = (carry::at(enters, b), carry::at(leaves, b));
        block(f, out, numbers, Label { id: b as u32 }, first, last);
    }
}

/// Returns how many registers the plan names.
fn plan(f: &Func, a: &mut Analyses, t: &mut Tables) -> u32
    requires { Good f.now }
    ensures { a.new.live ≡ a.old.live }
{
    for b in 0..f.nblocks {
        t.uses[b] = use_in(f, f.blocks[b].insts);
    }
    a.update(f);
    t.search(f, a)
}

/// Builds in `out` the function with those moves as loads.
pub fn write(f: &Func, out: &mut Func, numbers: &[u64], s: &mut Scratch)
    requires { Good f.now × Sized out.old × ScratchSized s.old }
    ensures pooled {
        Sized out.new × (out.new.full ≡ false → Pooled numbers.now (graph f.now) (graph out.new))
    }
    ensures sized { ScratchSized s.new }
{
    let registers = plan(f, &mut s.analyses, &mut s.pool);
    if carry::agrees(f, &s.pool.enters, &s.pool.leaves) {
        return write_by(f, out, numbers, &s.pool.enters, &s.pool.leaves, registers);
    }
    write_by(f, out, numbers, &[], &[], 0);
}
