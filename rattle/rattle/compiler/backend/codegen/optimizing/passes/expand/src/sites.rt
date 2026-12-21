// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What stands round a loop or a copy. These are searches, and nothing rests on their answers.

ghost { from Rattle.expand.specs.Searching use tracing };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.shallow.specs.Levels use Descends };

use ids::Label;
use machine::Width;
use mid::{Base, BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use shallow::{FixedStack, Nested};
use stack::Step;
use support::sort;

/// How many lines back an address is traced.
const MAX_TRACED: u32 = 6;

const ROOM: usize = MAX_TRACED as usize;

/// A search that has looked up this many registers answers no.
const MAX_ASKED: usize = 256;

/// The lines past these are not listed.
const LISTED: usize = 1 << 19;

const ROW_BITS: u32 = 24;

/// The register into which the line computes an address, and the base that it starts from.
fn address_of(inst: Inst) -> Option<(Reg, Base)> {
    match inst {
        Inst::Lea { dst, addr } => Some((dst, addr.base)),
        Inst::Move {
            dst,
            src: Operand::Reg { reg },
        }
        | Inst::Bin {
            op: BinOp::Add,
            dst,
            lhs: Operand::Reg { reg },
            ..
        }
        | Inst::Bin {
            op: BinOp::Sub,
            dst,
            lhs: Operand::Reg { reg },
            ..
        } if reg.id != dst.id => Some((dst, Base::Reg { reg })),
        _ => None,
    }
}

/// The register that the line fills from a word of this width.
fn width_of(inst: Inst) -> Option<(Reg, Width)> {
    match inst {
        Inst::Load { w, dst, .. } | Inst::Zext { from: w, dst, .. } => Some((dst, w)),
        _ => None,
    }
}

fn address_key(r: Reg) -> u64 {
    r.id as u64 * 2
}

fn width_key(r: Reg) -> u64 {
    r.id as u64 * 2 + 1
}

fn key_of(inst: Inst) -> Option<u64> {
    if let Some((dst, _)) = address_of(inst) {
        return Some(address_key(dst));
    }
    let (dst, _) = width_of(inst)?;
    Some(width_key(dst))
}

/// The lines of a function that may compute an address or show a width, by the register that they
/// write.
#[derive(Drop)]
pub struct Lines {
    /// Each is a key above a row, in rising order.
    pub keyed: [u64; LISTED],
    pub len: usize,
}

impl Lines {
    pub fn fill(&mut self, f: &Func)
        requires { Sized f.now }
    {
        let mut len = 0;
        for row in 0..f.ninsts {
            if let Some(key) = key_of(f.insts[row]) {
                if len < LISTED {
                    self.keyed[len] = key << ROW_BITS | row as u64;
                    len += 1;
                }
            }
        }
        sort::sort(&mut self.keyed[..len]);
        self.len = len;
    }

    /// Where the lines of the key start.
    fn first_of(&self, key: u64) -> usize {
        let (mut low, mut high) = (0, self.len.min(LISTED));
        while low < high {
            let middle = low + (high - low) / 2;
            if self.keyed[middle] >> ROW_BITS < key {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low
    }

    /// The line at `k`, if it has the key.
    fn line_at(&self, f: &Func, k: usize, key: u64) -> Option<Inst> {
        if k >= self.len || k >= LISTED || self.keyed[k] >> ROW_BITS != key {
            return None;
        }
        let row = (self.keyed[k] & ((1 << ROW_BITS) - 1)) as usize;
        f.insts.get(row).copied()
    }

    fn base_at(&self, f: &Func, k: usize, r: Reg) -> Option<Base> {
        let (_, base) = address_of(self.line_at(f, k, address_key(r))?)?;
        Some(base)
    }

    /// The width of the first load or extension that writes the register.
    pub fn width(&self, f: &Func, r: Reg) -> Option<Width> {
        let key = width_key(r);
        let (_, w) = width_of(self.line_at(f, self.first_of(key), key)?)?;
        Some(w)
    }
}

fn same_base(a: Base, b: Base) -> bool {
    match (a, b) {
        (Base::Reg { reg: x }, Base::Reg { reg: y }) => x.id == y.id,
        (Base::Area, Base::Area) => true,
        _ => false,
    }
}

/// Searches back from one base to another. The searches share `left`, the look-ups they may make.
#[derive(Drop)]
struct Trace<'a> {
    f: &'a Func,
    lines: &'a Lines,
    root: Base,
    left: usize,
}

#[derive(Clone, Copy)]
struct Traced {
    base: Base,
    depth: u32,
}

/// The lines from `next` on may compute the register.
#[derive(Clone, Copy)]
struct Writers {
    reg: Reg,
    next: usize,
    depth: u32,
}

impl<'a> Trace<'a> {
    fn new(f: &'a Func, lines: &'a Lines) -> Self {
        Trace {
            f,
            lines,
            root: Base::Area,
            left: MAX_ASKED,
        }
    }

    fn leads_to(&mut self, base: Base, root: Base) -> bool {
        self.root = root;
        let depth = MAX_TRACED;
        shallow::run(self, Traced { base, depth }, FixedStack::<_, ROOM>::new())
    }

    fn next_writer(&self, at: Writers) -> Step<Traced, Writers, bool>
        ensures { Descends tracing (at.depth + 1) (2 ^ 64 - at.next) result }
    {
        if at.next >= LISTED {
            return Step::Done(false);
        }
        let Some(base) = self.lines.base_at(self.f, at.next, at.reg) else {
            return Step::Done(false);
        };
        let (depth, next) = (at.depth, at.next + 1);
        Step::Call(Traced { base, depth }, Writers { next, ..at })
    }
}

impl Nested<Traced> for Trace<'_> {
    type Frame = Writers;

    type Value = bool;

    ghost levels = { tracing };

    fn start(&mut self, task: Traced) -> Step<Traced, Writers, bool> {
        if same_base(task.base, self.root) {
            return Step::Done(true);
        }
        let Base::Reg { reg } = task.base else {
            return Step::Done(false);
        };
        if task.depth == 0 || self.left == 0 {
            return Step::Done(false);
        }
        self.left -= 1;
        self.next_writer(Writers {
            reg,
            next: self.lines.first_of(address_key(reg)),
            depth: task.depth - 1,
        })
    }

    fn resume(&mut self, frame: Writers, found: bool) -> Step<Traced, Writers, bool> {
        if found {
            return Step::Done(true);
        }
        self.next_writer(frame)
    }
}

/// Whether some line makes the base an address in the frame.
pub fn is_framed(f: &Func, lines: &Lines, base: Base) -> bool {
    Trace::new(f, lines).leads_to(base, Base::Area)
}

/// Whether lines make both bases from one address, as for a copy within one buffer.
pub fn share_root(f: &Func, lines: &Lines, a: Base, b: Base) -> bool {
    let mut trace = Trace::new(f, lines);
    if trace.leads_to(a, b) || trace.leads_to(b, a) {
        return true;
    }
    let Base::Reg { reg } = b else {
        return false;
    };
    let first = lines.first_of(address_key(reg));
    for k in 0..MAX_ASKED {
        let Some(root) = lines.base_at(f, first.saturating_add(k), reg) else {
            return false;
        };
        if trace.leads_to(a, root) {
            return true;
        }
    }
    false
}

fn has_move(f: &Func, block: Label, counts_copies: bool) -> bool
    requires { Sized f.now × Shaped f.now }
{
    if block.id as usize >= f.nblocks {
        return false;
    }
    let insts = f.blocks[block.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Bulk { .. } = f.insts[row as usize] {
            return true;
        }
        if let Inst::Copy { .. } = f.insts[row as usize] {
            if counts_copies {
                return true;
            }
        }
    }
    false
}

/// Whether a branch to the block has a `Bulk`, or a `Copy` if `counts_copies`, on its other side.
/// The loop that the block enters then takes only what `vector` or `known` left it: short copies,
/// and ranges that meet.
pub fn is_beside_move(f: &Func, entry: Label, counts_copies: bool) -> bool
    requires { Sized f.now × Shaped f.now }
{
    for b in 0..f.nblocks {
        if let Term::Branch { yes, no, .. } = f.blocks[b].term {
            if (no.id == entry.id && has_move(f, yes, counts_copies))
                || (yes.id == entry.id && has_move(f, no, counts_copies))
            {
                return true;
            }
        }
    }
    false
}

/// Whether a branch leads to the block where a word is below a number up to `most`, as the test of
/// `known` does, whose copy may have been parted since.
pub fn is_past_gap(f: &Func, entry: Label, most: u64) -> bool
    requires { Sized f.now }
{
    for b in 0..f.nblocks {
        if let Term::Branch {
            test: Test::Int {
                cond: Cond::Uge,
                rhs: Operand::Imm { bits },
                ..
            },
            no,
            ..
        } = f.blocks[b].term
        {
            if no.id == entry.id && bits <= most {
                return true;
            }
        }
    }
    false
}
