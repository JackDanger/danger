// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hash table of value numbering. An entry is valid in the blocks that its block dominates.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.TheConstants use walk-tables-value_table-PARTS as PARTS };
ghost {
  from Rattle.simplify.specs.Walk.Table use
    Below as Below_, Finds, Gives, Grows, LoadRead, SameRows, Sized, Spans, Tabled
};
ghost { from RattleLemmas.Tests use Passes as T };

use ids::{Class, Label};
use machine::{Float, Size, Width};
use mid::{Addr, Base, BinOp, DivOp, FloatOp, Index, LaneOp, Operand, Reg, Test, UnOp};
use mid_flow::dom::Dom;
use mid_func::lanes;
use mid_func::operand::{reg, same, same_addr, same_test};
use support::word;
use wide_limits::VALUE_BITS;

/// An instruction without its destination.
#[derive(Clone, Copy)]
pub enum Expr {
    Const { bits: u64 },
    Bin {
        op: BinOp,
        s: Size,
        lhs: Operand,
        rhs: Operand,
    },
    Un { op: UnOp, s: Size, src: Reg },
    Zext { from: Width, src: Reg },
    Sext { from: Width, to: Size, src: Reg },
    Set { test: Test },
    Lea { addr: Addr },
    Address { at: u32 },
    Float { of: OnFloats },
    Changed { by: Change, src: Reg },
    /// `a * b + c`, rounded once.
    Fused { f: Float, a: Reg, b: Reg, c: Reg },
    /// The word of a step of a carry chain, or its carry.
    Limb { of: Limbs, carry: bool },
    /// Two words divided by one, or what that leaves.
    Divided {
        rest: bool,
        high: Reg,
        low: Reg,
        by: Reg,
    },
}

/// A step of a carry chain: `a + b + c`, or `a - b - c`.
#[derive(Clone, Copy)]
pub struct Limbs {
    pub less: bool,
    pub a: Reg,
    pub b: Reg,
    pub c: Reg,
}

/// What makes a float of one word, or a word of one float.
#[derive(Clone, Copy)]
pub enum Change {
    ToFloat { f: Float, s: Size },
    ToInt { f: Float, s: Size },
    ToFormat { to: Float },
    Negate { f: Float },
}

/// An operation on two floats.
#[derive(Clone, Copy)]
pub struct OnFloats {
    pub op: FloatOp,
    pub f: Float,
    pub lhs: Reg,
    pub rhs: Reg,
}

impl OnFloats {
    fn same(self, b: OnFloats) -> bool
        ensures { T result → self ≡ b }
    {
        if self.f != b.f || self.lhs.id != b.lhs.id || self.rhs.id != b.rhs.id {
            return false;
        }
        lanes::same_float(self.op, b.op)
    }
}

impl Change {
    fn same(self, b: Change) -> bool
        ensures { T result → self ≡ b }
    {
        match (self, b) {
            (Change::ToFloat { f, s }, Change::ToFloat { f: g, s: t }) => f == g && s == t,
            (Change::ToInt { f, s }, Change::ToInt { f: g, s: t }) => f == g && s == t,
            (Change::ToFormat { to }, Change::ToFormat { to: g }) => to == g,
            (Change::Negate { f }, Change::Negate { f: g }) => f == g,
            _ => false,
        }
    }
}

fn same_three(x: (Reg, Reg, Reg), y: (Reg, Reg, Reg)) -> bool
    ensures { T result → x ≡ y }
{
    x.0.id == y.0.id && x.1.id == y.1.id && x.2.id == y.2.id
}

impl Limbs {
    fn same(self, b: Limbs) -> bool
        ensures { T result → self ≡ b }
    {
        self.less == b.less && self.a.id == b.a.id && self.b.id == b.b.id && self.c.id == b.c.id
    }
}

#[derive(Clone, Copy)]
pub enum Key {
    Pure { expr: Expr },
    /// A load from this version of memory.
    Load {
        w: Width,
        addr: Addr,
        class: Class,
        version: u64,
    },
    /// The result of a division that has run.
    Divided {
        op: DivOp,
        s: Size,
        lhs: Operand,
        rhs: Operand,
    },
    /// The result of a `Select` of words.
    Chosen {
        test: Test,
        yes: Operand,
        no: Operand,
    },
    /// The outcome of a test, as a value of 1 or 0.
    Outcome { test: Test },
    /// The result of a line on lanes, in a register of this class.
    Lanes {
        op: LaneOp,
        w: Width,
        class: Class,
        lhs: Operand,
        rhs: Operand,
    },
    /// A word moved into a register of this class from another class.
    Moved { class: Class, src: Operand },
}

#[derive(Clone, Copy)]
pub struct Entry {
    // What a look-up reads of a row that it passes by comes first.
    pub block: Label,
    pub next: u32,
    pub key: Key,
    pub value: Operand,
}

pub const ENTRIES: usize = 1 << VALUE_BITS;

/// A link to a row has one more than the row below this, and a part of the hash of the row's key
/// above it, so that a look-up passes other keys by without comparing them. A list ends in 0.
const HALF_LINK: u32 = 2 * ENTRIES as u32;

/// How many parts of a hash a link tells apart.
const PARTS: u32 = u32::MAX / HALF_LINK + 1;

/// Rows are not indexed by their values, so `holds` looks at the newest alone.
const MAX_SCANNED: usize = 512;

/// No proof holds that a look-up finds each row: `Finds` speaks only of a row that is found. So
/// an error in `first_valid`, `may_hold`, `first_row`, `may_know` or the `h` given to `find_by` and
/// `add_by` can lose folds without failing a proof.
#[derive(Drop)]
pub struct Table {
    pub buckets: [u32; ENTRIES],
    /// A power of two.
    pub nbuckets: usize,
    pub entries: [Entry; ENTRIES],
    pub nentries: usize,
    /// The highest version of memory from which a row holds a load.
    pub newest: u64,
    /// The first row of that version, which is not the oldest row of the table.
    pub oldest: usize,
}

impl Table {
    pub fn clear(&mut self, expected: usize)
        requires { Sized self.old }
        ensures { Tabled self.new × (self.new.nentries ≡ 0) }
    {
        self.nbuckets = 64;
        while self.nbuckets < expected && self.nbuckets < ENTRIES {
            self.nbuckets *= 2;
        }
        for i in 0..self.nbuckets {
            self.buckets[i] = 0;
        }
        self.nentries = 0;
        self.newest = 0;
        self.oldest = 0;
    }

    /// False only if no row has this key.
    #[inline(always)]
    fn may_hold(&self, key: &Key) -> bool {
        match *key {
            Key::Load { version, .. } => version <= self.newest,
            _ => true,
        }
    }

    /// Notes that a row with this key is added.
    #[inline(always)]
    fn note(&mut self, key: &Key)
        ensures { SameRows self.old self.new }
    {
        let Key::Load { version, .. } = *key else {
            return;
        };
        if version > self.newest {
            self.newest = version;
            self.oldest = self.nentries;
        }
    }

    /// No row before this one has the key.
    #[inline(always)]
    fn first_row(&self, key: &Key) -> usize {
        match *key {
            Key::Load { version, .. } if version == self.newest => self.oldest,
            _ => 0,
        }
    }

    #[inline(always)]
    pub fn find(&self, dom: &Dom, key: &Key, at: Label) -> Option<Operand>
        requires { Tabled self.now × Spans dom.now self.now × (at.id < BLOCKS) }
        ensures { Finds dom.now self.now key.now at result }
    {
        if !self.may_hold(key) {
            return None;
        }
        self.find_from(dom, key, key.hash(), at, self.first_row(key))
    }

    /// The same by the key's hash, for a key of no load.
    #[inline(always)]
    pub fn find_by(&self, dom: &Dom, key: &Key, h: u64, at: Label) -> Option<Operand>
        requires { Tabled self.now × Spans dom.now self.now × (at.id < BLOCKS) }
        ensures { Finds dom.now self.now key.now at result }
    {
        self.find_from(dom, key, h, at, 0)
    }

    /// The same where no row before `first` has the key.
    #[inline(always)]
    fn find_from(&self, dom: &Dom, key: &Key, h: u64, at: Label, first: usize) -> Option<Operand>
        requires { Tabled self.now × Spans dom.now self.now × (at.id < BLOCKS) }
        ensures { Finds dom.now self.now key.now at result }
    {
        let part = part_of_hash(h);
        let mut link = self.buckets[self.bucket(h)];
        while (link % HALF_LINK) as usize > first {
            let entry = &self.entries[(link % HALF_LINK) as usize - 1];
            if link / HALF_LINK == part
                && entry.key.same_key(key)
                && dom.dominates(entry.block, at)
            {
                return Some(entry.value);
            }
            link = entry.next;
        }
        None
    }

    /// False only if no row has the outcome of a test of these two operands, in either order.
    #[inline(always)]
    pub fn may_know(&self, test: Test) -> bool
        requires { Tabled self.now }
    {
        let outcome = Key::Outcome { test };
        self.buckets[self.bucket(outcome.hash())] > 0
    }

    /// Whether one of the newest rows gives this value, in a block above `at`.
    pub fn holds(&self, dom: &Dom, value: Operand, at: Label) -> bool
        requires { Tabled self.now × Spans dom.now self.now × (at.id < BLOCKS) }
        ensures { T result → Gives dom.now self.now value at }
    {
        let first = if self.nentries > MAX_SCANNED {
            self.nentries - MAX_SCANNED
        } else {
            0
        };
        for i in first..self.nentries {
            let entry = &self.entries[i];
            if same(entry.value, value) && dom.dominates(entry.block, at) {
                return true;
            }
        }
        false
    }

    /// The first row of the list that is valid at `at`. No row before it is valid in `at` or in a
    /// block that the walk enters later, since the walk goes over the dominator tree in preorder.
    fn first_valid(&self, dom: &Dom, list: u32, at: Label) -> u32
        requires {
            Tabled self.now
            × Spans dom.now self.now
            × (at.id < BLOCKS)
            × Below_ list self.now.nentries
        }
        ensures { Below_ result self.now.nentries }
    {
        let mut link = list;
        while link % HALF_LINK > 0 {
            let entry = &self.entries[(link % HALF_LINK) as usize - 1];
            if dom.dominates(entry.block, at) {
                return link;
            }
            link = entry.next;
        }
        link
    }

    /// Adds an entry by its key's hash. Drops it if the table is full. The bucket's list loses the
    /// rows that finished branches left, so a key that recurs in each arm isn't passed once an arm.
    #[inline(always)]
    pub fn add_by(&mut self, dom: &Dom, key: Key, h: u64, value: Operand, block: Label)
        requires { Tabled self.old × Spans dom.now self.old × (block.id < BLOCKS) }
        ensures { Tabled self.new × Grows self.old self.new key value block }
    {
        if self.nentries < ENTRIES {
            self.note(&key);
            let at = self.bucket(h);
            let next = self.first_valid(dom, self.buckets[at], block);
            self.entries[self.nentries] = Entry {
                key,
                value,
                block,
                next,
            };
            self.buckets[at] = part_of_hash(h) * HALF_LINK + self.nentries as u32 + 1;
            self.nentries += 1;
        }
    }

    pub fn len(&self) -> usize
        ensures { result ≡ self.now.nentries }
    {
        self.nentries
    }

    /// The load that the row records, if it is of this version and valid at `at`.
    pub fn load_at(&self, dom: &Dom, row: usize, of: u64, at: Label) -> Loaded
        requires {
            Tabled self.now × Spans dom.now self.now × (at.id < BLOCKS) × (row < self.now.nentries)
        }
        ensures { LoadRead dom.now self.now row of at result }
    {
        let entry = &self.entries[row];
        match entry.key {
            Key::Load {
                w,
                addr,
                class,
                version,
            } if version == of && dom.dominates(entry.block, at) => Loaded::From {
                w,
                addr,
                class,
                value: entry.value,
            },
            _ => Loaded::None,
        }
    }

    #[inline(always)]
    fn bucket(&self, h: u64) -> usize
        requires { Tabled self.now }
        ensures { result < self.now.nbuckets }
    {
        h as usize & (self.nbuckets - 1)
    }
}

#[derive(Drop)]
pub enum Loaded {
    None,
    From {
        w: Width,
        addr: Addr,
        class: Class,
        value: Operand,
    },
}

impl Key {
    #[inline(always)]
    pub fn hash(&self) -> u64 {
        // The first number tells the kinds of key apart. The loads of one place stand side by side
        // in the order of their versions, so that a store carries loads to buckets near each other
        // in memory.
        match *self {
            Key::Load { addr, version, .. } => mix_addr(1, addr) ^ version,
            Key::Outcome { test } => mix_test(2, test),
            Key::Chosen { test, .. } => mix_test(11, test),
            Key::Divided { lhs, rhs, .. } => mix_operand(mix_operand(10, lhs), rhs),
            Key::Lanes { lhs, rhs, .. } => mix_operand(mix_operand(12, lhs), rhs),
            Key::Moved { src, .. } => mix_operand(13, src),
            Key::Pure { expr } => match expr {
                Expr::Const { bits } => mix(3, bits),
                Expr::Bin { op, lhs, rhs, .. } => mix_operand(
                    mix_operand(mix(4, op as u64), lhs),
                    rhs,
                ),
                Expr::Un { src, .. } => mix(5, src.id as u64),
                Expr::Zext { src, .. } => mix(6, src.id as u64),
                Expr::Sext { src, .. } => mix(7, src.id as u64),
                Expr::Set { test } => mix_test(8, test),
                Expr::Lea { addr } => mix_addr(9, addr),
                Expr::Address { at } => mix(14, at as u64),
                Expr::Float { of } => mix(mix(15, of.lhs.id as u64), of.rhs.id as u64),
                Expr::Changed { src, .. } => mix(17, src.id as u64),
                Expr::Fused { a, c, .. } => mix(mix(18, a.id as u64), c.id as u64),
                Expr::Limb { of, .. } => mix(mix(16, of.a.id as u64), of.c.id as u64),
                Expr::Divided { low, by, .. } => mix(mix(19, low.id as u64), by.id as u64),
            },
        }
    }

    #[inline(always)]
    fn same_key(&self, b: &Key) -> bool
        ensures { T result → self.now ≡ b.now }
    {
        match *self {
            Key::Pure { expr } => {
                if let Key::Pure { expr: other } = *b {
                    return expr.same_expr(other);
                }
            }
            Key::Load {
                w,
                addr,
                class,
                version,
            } => {
                if let Key::Load {
                    w: x,
                    addr: at,
                    class: c,
                    version: v,
                } = *b
                {
                    return w == x && same_addr(addr, at) && class == c && version == v;
                }
            }
            Key::Divided { op, s, lhs, rhs } => {
                if let Key::Divided {
                    op: o,
                    s: t,
                    lhs: l,
                    rhs: r,
                } = *b
                {
                    return op == o && s == t && same(lhs, l) && same(rhs, r);
                }
            }
            Key::Chosen { test, yes, no } => {
                if let Key::Chosen {
                    test: other,
                    yes: y,
                    no: n,
                } = *b
                {
                    return same_test(test, other) && same(yes, y) && same(no, n);
                }
            }
            Key::Outcome { test } => {
                if let Key::Outcome { test: other } = *b {
                    return same_test(test, other);
                }
            }
            Key::Lanes {
                op,
                w,
                class,
                lhs,
                rhs,
            } => {
                if let Key::Lanes {
                    op: o,
                    w: x,
                    class: c,
                    lhs: l,
                    rhs: r,
                } = *b
                {
                    return lanes::same(op, o)
                        && w == x
                        && class == c
                        && same(lhs, l)
                        && same(rhs, r);
                }
            }
            Key::Moved { class, src } => {
                if let Key::Moved {
                    class: c,
                    src: from,
                } = *b
                {
                    return class == c && same(src, from);
                }
            }
        }
        false
    }
}

impl Expr {
    fn same_expr(self, b: Expr) -> bool
        ensures { T result → self ≡ b }
    {
        match self {
            Expr::Const { bits } => {
                if let Expr::Const { bits: other } = b {
                    return bits == other;
                }
            }
            Expr::Bin { op, s, lhs, rhs } => {
                if let Expr::Bin {
                    op: o,
                    s: t,
                    lhs: l,
                    rhs: r,
                } = b
                {
                    return op == o && s == t && same(lhs, l) && same(rhs, r);
                }
            }
            Expr::Un { op, s, src } => {
                if let Expr::Un {
                    op: o,
                    s: t,
                    src: x,
                } = b
                {
                    return op == o && s == t && src.id == x.id;
                }
            }
            Expr::Zext { from, src } => {
                if let Expr::Zext { from: w, src: x } = b {
                    return from == w && src.id == x.id;
                }
            }
            Expr::Sext { from, to, src } => {
                if let Expr::Sext {
                    from: w,
                    to: t,
                    src: x,
                } = b
                {
                    return from == w && to == t && src.id == x.id;
                }
            }
            Expr::Set { test } => {
                if let Expr::Set { test: other } = b {
                    return same_test(test, other);
                }
            }
            Expr::Lea { addr } => {
                if let Expr::Lea { addr: other } = b {
                    return same_addr(addr, other);
                }
            }
            Expr::Address { at } => {
                if let Expr::Address { at: other } = b {
                    return at == other;
                }
            }
            Expr::Float { of } => {
                if let Expr::Float { of: other } = b {
                    return of.same(other);
                }
            }
            Expr::Changed { by, src } => {
                if let Expr::Changed { by: other, src: x } = b {
                    return src.id == x.id && by.same(other);
                }
            }
            Expr::Fused { f, a, b: y, c } => {
                if let Expr::Fused {
                    f: g,
                    a: p,
                    b: q,
                    c: r,
                } = b
                {
                    return f == g && same_three((a, y, c), (p, q, r));
                }
            }
            Expr::Limb { of, carry } => {
                if let Expr::Limb {
                    of: other,
                    carry: side,
                } = b
                {
                    return carry == side && of.same(other);
                }
            }
            Expr::Divided {
                rest,
                high,
                low,
                by,
            } => {
                if let Expr::Divided {
                    rest: other,
                    high: p,
                    low: q,
                    by: r,
                } = b
                {
                    return rest == other && same_three((high, low, by), (p, q, r));
                }
            }
        }
        false
    }
}

/// The part of a hash that links hold. The number of a bucket comes from lower bits.
fn part_of_hash(h: u64) -> u32
    ensures { result < PARTS }
{
    ((h / HALF_LINK as u64) % PARTS as u64) as u32
}

fn mix(h: u64, x: u64) -> u64 {
    let y = h ^ x;
    let z = (y & 0xffff_ffff) * 0x9e37_79b1;
    z ^ (z >> 29) ^ (y >> 32)
}

fn mix_operand(h: u64, operand: Operand) -> u64 {
    mix(h, word_of(operand))
}

/// The number by which an operand is mixed.
fn word_of(operand: Operand) -> u64 {
    match operand {
        Operand::Reg { reg } => reg.id as u64,
        Operand::Imm { bits } => bits,
    }
}

/// One hash for every test of these two operands, in either order, which `may_know` relies on.
fn mix_test(h: u64, test: Test) -> u64 {
    let (a, b) = match test {
        Test::Int { lhs, rhs, .. } => (word_of(lhs), word_of(rhs)),
        Test::Float { lhs, rhs, .. } => (lhs.id as u64, rhs.id as u64),
    };
    if a < b {
        mix(mix(h, a), b)
    } else {
        mix(mix(h, b), a)
    }
}

fn mix_addr(h: u64, addr: Addr) -> u64 {
    let disp = word::unsigned(addr.disp as i64);
    let base = match addr.base {
        Base::Reg { reg } => reg.id as u64,
        Base::Area => 0,
    };
    let index = match addr.index {
        Index::Scaled { reg, .. } => reg.id as u64,
        Index::None => 0,
    };
    // The shifts keep the numbers of registers out of the low bits, where `h` and a small
    // displacement lie.
    let start = mix(h, base << 15) ^ (index << 17);
    mix(start, disp)
}
