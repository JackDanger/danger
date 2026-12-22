// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a block that is a loop and only copies or fills, one element each turn.

ghost {
  from Rattle.expand.specs.View use
    Counts, IsLoad, Loops, Moves, Repeats, Stores, loop_of, source_of
};
ghost { from Rattle.expand.types use turns-Source as Source };
ghost { from Rattle.expand_theory.specs.Lemmas.Bulk.Sounding use scale_for };
ghost {
  from Rattle.expand_theory.specs.Turning use
    Fixed, Kept, KeptBase, KeptIndex, NotLoaded, OneByte, Sound, Sourced, Steps, StepsAt, again,
    base_renamed, index_renamed, renamed, swapped
};
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from RattleLemmas.Tests use Passes as T };

use ids::Label;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg, same, same_addr};
use support::word;

/// What a turn stores: what it loads, or an element whose bytes all equal the lowest of `value`.
#[derive(Clone, Copy)]
pub enum Source {
    Loaded { from: Addr, loaded: Reg },
    Byte { value: Operand },
    /// A byte loaded at an address that does not step. A store there writes the same byte, so
    /// every turn loads that byte.
    Reread { from: Addr, loaded: Reg },
}

/// `at` takes `phi`, an element goes to `to`, `sum` is `at + 1` and goes to `phi`, and the
/// block repeats while `sum` is below `end`.
#[derive(Clone, Copy)]
pub struct Loop {
    pub head: Label,
    pub phi: Reg,
    pub at: Reg,
    pub sum: Reg,
    pub end: Operand,
    pub w: Width,
    pub to: Addr,
    pub source: Source,
    pub exit: Label,
}

fn swapped(r: Reg, old: Reg, new: Reg) -> Reg
    ensures { result ≡ swapped r old new }
{
    if r.id == old.id { new } else { r }
}

/// The address with `new` where it names `old`.
pub fn renamed(addr: Addr, old: Reg, new: Reg) -> Addr
    ensures { result ≡ renamed addr old new }
{
    Addr {
        base: base_renamed(addr.base, old, new),
        index: index_renamed(addr.index, old, new),
        disp: addr.disp,
    }
}

fn base_renamed(base: Base, old: Reg, new: Reg) -> Base
    ensures { result ≡ base_renamed base old new }
{
    match base {
        Base::Reg { reg } => Base::Reg {
            reg: swapped(reg, old, new),
        },
        Base::Area => Base::Area,
    }
}

fn index_renamed(index: Index, old: Reg, new: Reg) -> Index
    ensures { result ≡ index_renamed index old new }
{
    match index {
        Index::Scaled { reg, scale } => Index::Scaled {
            reg: swapped(reg, old, new),
            scale,
        },
        Index::None => Index::None,
    }
}

fn scale_for(w: Width) -> Scale
    ensures { result ≡ scale_for w }
{
    match w {
        Width::W8 => Scale::X1,
        Width::W16 => Scale::X2,
        Width::W32 => Scale::X4,
        Width::W64 => Scale::X8,
    }
}

impl Source {
    fn not_loaded(self, r: Reg) -> bool
        ensures { T result → NotLoaded (source_of self) r.id }
    {
        match self {
            Source::Loaded { loaded, .. } => r.id != loaded.id,
            Source::Byte { .. } => true,
            Source::Reread { loaded, .. } => r.id != loaded.id,
        }
    }
}

impl Loop {
    /// Whether the register is `at`, `phi` or `sum`, which count the turns.
    fn counts_in(&self, r: Reg) -> bool
        ensures {
            T (not result)
            → (r.id ≢ self.now.at.id) × (r.id ≢ self.now.phi.id) × (r.id ≢ self.now.sum.id)
        }
    {
        r.id == self.at.id || r.id == self.phi.id || r.id == self.sum.id
    }

    /// Whether no turn writes the register.
    fn keeps(&self, r: Reg) -> bool
        ensures { T result → Kept (loop_of self.now) r.id }
    {
        !self.counts_in(r) && self.source.not_loaded(r)
    }

    fn keeps_operand(&self, operand: Operand) -> bool
        ensures { T result → Fixed (loop_of self.now) operand }
    {
        match operand {
            Operand::Reg { reg } => self.keeps(reg),
            Operand::Imm { .. } => true,
        }
    }

    /// Whether the address is `at` elements past one that every turn keeps.
    fn steps(&self, addr: Addr) -> bool
        ensures { T result → Steps (loop_of self.now) addr }
    {
        self.steps_at(addr.base, addr.index)
    }

    fn steps_at(&self, base: Base, index: Index) -> bool
        ensures { T result → StepsAt (loop_of self.now) base index }
    {
        let Index::Scaled { reg, scale } = index else {
            return false;
        };
        if scale != scale_for(self.w) {
            return false;
        }
        let Base::Reg { reg: from } = base else {
            return reg.id == self.at.id;
        };
        if reg.id == self.at.id {
            return self.keeps(from);
        }
        from.id == self.at.id && self.w == Width::W8 && self.keeps(reg)
    }

    fn is_sound(&self) -> bool
        ensures { T result → Sound (loop_of self.now) }
    {
        self.is_sourced(self.source)
            && self.steps(self.to)
            && self.keeps_operand(self.end)
            && self.at.id != self.phi.id
            && self.at.id != self.sum.id
            && self.phi.id != self.sum.id
    }

    fn is_sourced(&self, source: Source) -> bool
        ensures { T result → Sourced (loop_of self.now) (source_of source) }
    {
        match source {
            Source::Loaded { from, loaded } => self.loads(from, loaded),
            Source::Byte { value } => self.fills(value),
            Source::Reread { from, loaded } => self.reloads(from, loaded),
        }
    }

    fn loads(&self, from: Addr, loaded: Reg) -> bool
        ensures { T result → Sourced (loop_of self.now) (source_of (Source.Loaded from loaded)) }
    {
        self.steps(from) && !self.counts_in(loaded)
    }

    fn keeps_base(&self, base: Base) -> bool
        ensures { T result → KeptBase (loop_of self.now) base }
    {
        match base {
            Base::Reg { reg } => self.keeps(reg),
            Base::Area => true,
        }
    }

    fn keeps_index(&self, index: Index) -> bool
        ensures { T result → KeptIndex (loop_of self.now) index }
    {
        match index {
            Index::Scaled { reg, .. } => self.keeps(reg),
            Index::None => true,
        }
    }

    fn reloads(&self, from: Addr, loaded: Reg) -> bool
        ensures { T result → Sourced (loop_of self.now) (again from loaded) }
    {
        self.keeps_base(from.base)
            && self.keeps_index(from.index)
            && self.w == Width::W8
            && !self.counts_in(loaded)
    }

    fn fills(&self, value: Operand) -> bool
        ensures { T result → Sourced (loop_of self.now) (source_of (Source.Byte value)) }
    {
        self.keeps_operand(value) && has_one_byte(self.w, value)
    }
}

pub fn has_one_byte(w: Width, value: Operand) -> bool
    ensures { T result → OneByte w value }
{
    match value {
        Operand::Reg { .. } => w == Width::W8,
        Operand::Imm { bits } => {
            word::low(w, bits) == word::low(w, (bits & 0xff) * 0x0101_0101_0101_0101)
        }
    }
}

#[derive(Drop)]
enum Stored {
    By { w: Width, to: Addr, source: Source },
    None,
}

/// A load whose address names `at` steps with the loop, and any other stays at one address.
fn load_of(at: Reg, from: Addr, loaded: Reg) -> Source
    ensures { IsLoad from loaded result }
{
    if same_addr(from, renamed(from, at, loaded)) {
        Source::Reread { from, loaded }
    } else {
        Source::Loaded { from, loaded }
    }
}

/// What `store` stores, in a block of `len` rows whose second is `second`.
fn store_of(len: u32, at: Reg, second: Inst, store: Inst) -> Stored
    ensures { Stores len second store result }
{
    let Inst::Store { w, addr: to, src } = store else {
        return Stored::None;
    };
    if len == 4 {
        let source = Source::Byte { value: src };
        return Stored::By { w, to, source };
    }
    match second {
        Inst::Load {
            w: width,
            dst: loaded,
            addr: from,
        } if width == w && same(src, reg(loaded)) => {
            let source = load_of(at, from, loaded);
            Stored::By { w, to, source }
        }
        _ => Stored::None,
    }
}

#[derive(Drop)]
enum Again {
    While {
        next: Operand,
        end: Operand,
        head: Label,
        exit: Label,
    },
    None,
}

fn repeats(term: Term) -> Again
    ensures { Repeats term result }
{
    match term {
        Term::Branch {
            test: Test::Int {
                cond: Cond::Ult,
                w: Width::W64,
                lhs: next,
                rhs: end,
            },
            yes: head,
            no: exit,
        } => Again::While {
            next,
            end,
            head,
            exit,
        },
        _ => Again::None,
    }
}

/// An instruction that writes `dst` from the register `src`.
#[derive(Drop)]
enum Step {
    Of { dst: Reg, src: Reg },
    None,
}

fn moved(inst: Inst) -> Step
    ensures { Moves inst result }
{
    match inst {
        Inst::Move {
            dst,
            src: Operand::Reg { reg: src },
        } => Step::Of { dst, src },
        _ => Step::None,
    }
}

fn counted(inst: Inst) -> Step
    ensures { Counts inst result }
{
    match inst {
        Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            dst,
            lhs: Operand::Reg { reg: src },
            rhs,
        } if same(rhs, imm(1)) => Step::Of { dst, src },
        _ => Step::None,
    }
}

/// The loop at `head`, where that block only copies or fills.
pub fn find(f: &Func, head: Label) -> Option<Loop>
    requires { Sized f.now × Shaped f.now × (head.id < f.now.nblocks) }
    ensures { Loops f.now head result }
{
    let Block { insts, term } = f.blocks[head.id as usize];
    if insts.len < 4 || insts.len > 5 {
        return None;
    }
    let first = insts.first as usize;
    let past = first + insts.len as usize;
    let Again::While {
        next,
        end,
        head: back,
        exit,
    } = repeats(term)
    else {
        return None;
    };
    let Step::Of { dst: at, src: phi } = moved(f.insts[first]) else {
        return None;
    };
    let Step::Of {
        dst: sum,
        src: from,
    } = counted(f.insts[past - 2])
    else {
        return None;
    };
    let Step::Of { dst, src: value } = moved(f.insts[past - 1]) else {
        return None;
    };
    let Stored::By { w, to, source } = store_of(
        insts.len,
        at,
        f.insts[first + 1],
        f.insts[past - 3],
    ) else {
        return None;
    };
    if from.id != at.id || value.id != sum.id || dst.id != phi.id {
        return None;
    }
    if back.id != head.id || !same(next, reg(sum)) {
        return None;
    }
    let found = Loop {
        head,
        phi,
        at,
        sum,
        end,
        w,
        to,
        source,
        exit,
    };
    if !found.is_sound() {
        return None;
    }
    Some(found)
}

/// Whether the block is a loop that only fills.
pub fn fills(f: &Func, head: Label) -> bool
    requires { Sized f.now × Shaped f.now × (head.id < f.now.nblocks) }
{
    match find(f, head) {
        Some(found) => match found.source {
            Source::Loaded { .. } => false,
            Source::Byte { .. } | Source::Reread { .. } => true,
        },
        None => false,
    }
}
