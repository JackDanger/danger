// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a turn reads and writes, and the tests that show that turns may run side by side.

pub mod parts;
mod spaced;

ghost { from Rattle.expand_theory.specs.Running use Begun };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.specs.Sizes use factor, width };
ghost { from Rattle.machine.types use Scale };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Meaning use test };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Addr, Base };
ghost {
  from Rattle.vector.specs.Turns.Ranged use
    Addressed, Close, DispNear, ItemOf, Moving, Opens, Places, RangesOk, ReadAt, Spare, Spares,
    SparesAt, Starting, Starts, Still, StillAt, Tabled, Takes, ThirdOf, Trebled, ahead_of, at_most,
    heading, no_range, range_of, stride_of, touch_of
};
ghost { from Rattle.vector.specs.Turns.Roles use Wf };
ghost { from Rattle.vector.specs.Sizes use RangesSized };
ghost { from Rattle.vector.specs.View use Found, InTable, len_of };
ghost { from Rattle.vector_theory.specs.Guards use Gives, Guards };
ghost { from RattleLemmas.Integers use leb_by_signs as le_z };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use FitsSigned as SFits, bytes, w64 };
ghost { from native.List use get_or };
ghost { from std.Bool use cond as pick };

use crate::roles::kept::stays;
use crate::roles::{Role, Roles};
use crate::turn::{ROWS, Turn};
use expand::emit::branch;
use ids::Label;
use machine::{Scale, Width};
use mid::{Addr, Base, Func, Index, Inst, Operand, Reg, Test};
use mid_func::build;
use mid_func::operand::same_start;
use support::word;

/// A turn with more ranges stays as it is, since the tests grow with the square of their number.
const RANGES: usize = 12;

/// The most bytes that a range steps by in a turn: 256 floats, a stride that a matrix often has.
const MAX_STRIDE: u64 = 1024;

/// A loop is vectorized only if its displacements lie within this. A body moves one by up to 8192.
pub const MAX_DISP: i32 = i32::MAX - 8192;

/// The accesses through one base and index. In the first turn they touch the bytes `from .. past`
/// after `start`, and each turn moves them `stride` bytes the way that the counter goes, or the
/// other way if the range is `against` it.
#[derive(Clone, Copy)]
pub struct Range {
    pub addr: Addr,
    pub start: Reg,
    pub stride: u64,
    pub from: i64,
    pub past: i64,
    pub stores: bool,
    pub against: bool,
}

impl Range {
    /// The way that the range goes, where `way` is the way that the counter goes.
    pub fn heading(self, way: u64) -> u64
        ensures { result ≡ heading self way }
    {
        if self.against { word::neg(way) } else { way }
    }
}

#[derive(Drop)]
pub struct Ranges {
    /// A range may run against the counter.
    pub lax: bool,
    pub all: [Range; RANGES],
    pub len: usize,
    /// The range of each row that reads or writes.
    pub of: [usize; ROWS],
}

/// The bytes by which a range moves in a turn, as one lane. A row's access starts `before` bytes
/// into it.
#[derive(Clone, Copy)]
pub struct Item {
    pub w: Width,
    pub before: u32,
}

/// The displacements of a range that `Ranges::item` looks at lie within this.
const NEAR: i64 = 1 << 33;

/// What a row touches.
#[derive(Clone, Copy)]
pub struct Touch {
    pub addr: Addr,
    pub w: Width,
    pub stores: bool,
}

pub fn access(inst: Inst) -> Option<Touch>
    ensures { result ≡ touch_of inst }
{
    match inst {
        Inst::Load { w, addr, .. } => Some(Touch {
            addr,
            w,
            stores: false,
        }),
        Inst::Store { w, addr, .. } => Some(Touch {
            addr,
            w,
            stores: true,
        }),
        _ => None,
    }
}

fn scale_of(stride: u64) -> Option<Scale>
    ensures { (s : Scale) → result ≡ Option.some s → factor s ≡ stride }
{
    match stride {
        1 => Some(Scale::X1),
        2 => Some(Scale::X2),
        4 => Some(Scale::X4),
        8 => Some(Scale::X8),
        _ => None,
    }
}

fn are_three(stride: u64) -> bool
    ensures { result ≡ true → (stride ≡ 3) ⊎ (stride ≡ 6) }
{
    stride == 3 || stride == 6
}

/// Where the lowest of `turns` accesses lies, at this index from the range's start.
fn lowest(range: &Range, index: Index, disp: i32, turns: u32, way: u64) -> Option<Addr>
    requires { (1 ≤ turns) × (turns ≤ 1024) × (range.now.stride ≤ 1024) }
    ensures {
        (found : Addr)
        → result ≡ Option.some found
        → (found.base ≡ Base.Reg range.now.start)
          × (found.index ≡ index)
          × (found.disp +ℤ pos (pick (eqb way 1) 0 ((turns - 1) * range.now.stride)) ≡ disp)
    }
{
    let back = if way == 1 {
        0
    } else {
        (turns - 1) * range.stride as u32
    };
    if back > MAX_DISP as u32 || disp < i32::MIN + back as i32 {
        return None;
    }
    let base = Base::Reg { reg: range.start };
    let disp = disp - back as i32;
    Some(Addr { base, index, disp })
}

/// How far `b` lies ahead of `a`, the way that the counter goes.
fn ahead_of(a: Addr, b: Addr, way: u64) -> i64
    ensures { (result ≡ ahead_of way a b) × SFits w64 result }
{
    if way == 1 {
        b.disp as i64 - a.disp as i64
    } else {
        a.disp as i64 - b.disp as i64
    }
}

fn lower(a: i64, b: i64) -> i64
    ensures { T (le_z result a) × T (le_z result b) × ((result ≡ a) ⊎ (result ≡ b)) }
{
    if a < b {
        return a;
    }
    b
}

fn higher(a: i64, b: i64) -> i64
    ensures { T (le_z a result) × T (le_z b result) × ((result ≡ a) ⊎ (result ≡ b)) }
{
    if a > b {
        return a;
    }
    b
}

/// How far before `disp` an item of the range may start: items count from the range's first byte,
/// and none passes its last.
fn lead(range: &Range, disp: i32, stride: u32) -> Option<u32>
    requires { (0 < stride) × (stride ≤ 8) }
    ensures { (n : ℕ) → result ≡ Option.some n → n ≤ 8 }
{
    let at = disp as i64;
    if range.from < -NEAR || range.from > at || range.past > NEAR || range.past < at {
        return None;
    }
    let into = ((at - range.from) as u64 % stride as u64) as u32;
    let left = (range.past - at) as u64;
    if left >= stride as u64 {
        return Some(into);
    }
    Some(into.max(stride - left as u32))
}

/// The displacement of byte `k` of an item that starts `before` bytes below the address.
fn byte_at(addr: Addr, before: u32, k: u32) -> i64
    requires { (before ≤ 8) × (k ≤ 8) }
    ensures { (result ≡ (addr.disp -ℤ pos before) +ℤ pos k) × Close result }
{
    addr.disp as i64 - before as i64 + k as i64
}

/// Whether an access of this width touches the byte at the displacement `at`.
fn has_byte(addr: Addr, w: Width, at: i64) -> bool
    requires { Close at }
    ensures {
        T result → at_most addr.disp at × at_most (at +ℤ pos 1) (addr.disp +ℤ pos (bytes (width w)))
    }
{
    let into = at - addr.disp as i64;
    0 <= into && into < word::bytes(w) as i64
}

/// Whether the row may join the range: one that runs against the counter is touched a stride at a
/// time.
fn suits(range: Range, a: Touch) -> bool
    ensures { result ≡ true → range.against ≡ true → bytes (width a.w) ≡ range.stride }
{
    !range.against || range.stride == word::bytes(a.w) as u64
}

/// Ends `block` with the test, and opens the block where it holds.
pub fn require(out: &mut Func, block: Label, holds: Test, otherwise: Label) -> Label
    requires {
        Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × (otherwise.id < BLOCKS)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id otherwise.id (λ area ρ ρ'. test ρ holds ≡ true)
    }
{
    let next = build::label(out);
    branch(out, block, holds, next, otherwise);
    build::start(out, next);
    next
}

impl Ranges {
    pub fn new() -> Ranges
        ensures { RangesSized result }
    {
        let addr = Addr {
            base: Base::Area,
            index: Index::None,
            disp: 0,
        };
        Ranges {
            all: [Range {
                addr,
                start: Reg { id: 0 },
                stride: 0,
                from: 0,
                past: 0,
                stores: false,
                against: false,
            }; RANGES],
            lax: false,
            len: 0,
            of: [0; ROWS],
        }
    }

    fn find(&self, addr: Addr) -> Option<usize>
        requires { RangesSized self.now }
        ensures { (k : ℕ) → result ≡ Option.some k → Starts self.now addr k }
    {
        for k in 0..self.len {
            if same_start(self.all[k].addr, addr) {
                return Some(k);
            }
        }
        None
    }

    /// Opens the range that starts at `addr`, whose start is the address in the first turn.
    fn open(&mut self, f: &Func, t: &Turn, r: &Roles, out: &mut Func, addr: Addr, way: u64) -> bool
        requires {
            InTable f.now t.now × Sized out.old × RangesSized self.old × Wf r.now × DispNear addr
        }
        ensures {
            Sized out.new
            × RangesSized self.new
            × Opens f.now t.now r.now out.old out.new addr way self.old self.new result
        }
    {
        let Role::Step { start, by } = r.address(f, t, out, addr) else {
            return false;
        };
        let Operand::Reg { reg: start } = start else {
            return false;
        };
        let along = word::mul(by, way);
        let against = self.lax && along > MAX_STRIDE;
        let stride = if against { word::neg(along) } else { along };
        if self.len == RANGES || stride > MAX_STRIDE {
            return false;
        }
        if t.writer(f, start).is_some() {
            return false;
        }
        self.all[self.len] = Range {
            addr,
            start,
            stride,
            from: addr.disp as i64,
            past: addr.disp as i64,
            stores: false,
            against,
        };
        self.len += 1;
        true
    }

    /// The range of `addr`, which is opened if there is none.
    fn place(
        &mut self,
        f: &Func,
        t: &Turn,
        r: &Roles,
        out: &mut Func,
        addr: Addr,
        way: u64,
    ) -> Option<usize>
        requires {
            InTable f.now t.now × Sized out.old × RangesSized self.old × Wf r.now × DispNear addr
        }
        ensures {
            Sized out.new
            × RangesSized self.new
            × Places f.now t.now r.now out.old out.new addr way self.old self.new result
            × DispNear addr
        }
    {
        if let Some(k) = self.find(addr) {
            return Some(k);
        }
        if !self.open(f, t, r, out, addr, way) {
            return None;
        }
        Some(self.len - 1)
    }

    /// Adds the row to its range, if it reads or writes.
    fn take_row(
        &mut self,
        f: &Func,
        t: &Turn,
        r: &Roles,
        out: &mut Func,
        row: usize,
        way: u64,
    ) -> bool
        requires {
            Found f.now t.now
            × Sized out.old
            × RangesSized self.old
            × Wf r.now
            × (row < len_of f.now t.now)
        }
        ensures {
            Sized out.new
            × RangesSized self.new
            × Takes f.now t.now r.now out.old out.new row way self.old self.new result
        }
    {
        let Some(a) = access(t.row(f, row)) else {
            return true;
        };
        if a.addr.disp > MAX_DISP || a.addr.disp < -MAX_DISP {
            return false;
        }
        let Some(nth) = self.place(f, t, r, out, a.addr, way) else {
            return false;
        };
        let old = self.all[nth];
        if !suits(old, a) {
            return false;
        }
        self.of[row] = nth;
        let from = a.addr.disp as i64;
        let past = from + word::bytes(a.w) as i64;
        self.all[nth] = Range {
            addr: old.addr,
            start: old.start,
            stride: old.stride,
            from: lower(from, old.from),
            past: higher(past, old.past),
            stores: old.stores | a.stores,
            against: old.against,
        };
        true
    }

    /// Lists the ranges, and writes the lines that give their starts. `way` is the counter's step,
    /// and with `lax` a range may run against it.
    pub fn fill(
        &mut self,
        f: &Func,
        t: &Turn,
        r: &Roles,
        out: &mut Func,
        way: u64,
        lax: bool,
    ) -> bool
        requires { Found f.now t.now × Sized out.old × RangesSized self.old × Wf r.now }
        ensures {
            Sized out.new
            × RangesSized self.new
            × (result ≡ true → Whole out.new → RangesOk f.now t.now self.new out.new.nregs)
            × Gives out.old out.new (λ area ρ ρ'.
              result ≡ true → Starting f.now t.now r.now out.old.nregs self.new way area ρ ρ')
        }
    {
        self.len = 0;
        self.lax = lax;
        let row_end = t.len();
        for row in 0..row_end {
            if !self.take_row(f, t, r, out, row, way) {
                return false;
            }
        }
        let _kept = row_end; // The loop's invariant reads this.
        true
    }

    /// Whether a row that reads from a place that stays has a range that stays, and a row that
    /// stores has one that moves.
    fn is_still(&self, f: &Func, t: &Turn, row: usize) -> bool
        requires { InTable f.now t.now × RangesSized self.now × (row < len_of f.now t.now) }
        ensures { result ≡ true → StillAt f.now t.now self.now row }
    {
        let Some(a) = access(t.row(f, row)) else {
            return true;
        };
        if self.stride(row) == 0 {
            !a.stores
        } else {
            !stays(f, t, a.addr)
        }
    }

    fn are_still(&self, f: &Func, t: &Turn) -> bool
        requires { InTable f.now t.now × RangesSized self.now }
        ensures { result ≡ true → Still f.now t.now self.now × Moving f.now t.now self.now }
    {
        for row in 0..t.len() {
            if !self.is_still(f, t, row) {
                return false;
            }
        }
        true
    }

    /// The range of the row.
    pub fn of_row(&self, row: usize) -> usize
        requires { Tabled self.now × (row < 512) }
        ensures { (result ≡ get_or self.now.of row 0) × (result < 12) }
    {
        self.of[row]
    }

    /// Where the row's range starts, less the displacement.
    pub fn start(&self, row: usize) -> Reg
        requires { Tabled self.now × (row < 512) }
        ensures { result ≡ (range_of self.now row).start }
    {
        self.all[self.of[row]].start
    }

    /// Whether a row stores to the row's range.
    pub fn is_stored(&self, row: usize) -> bool
        requires { Tabled self.now × (row < 512) }
        ensures { result ≡ (range_of self.now row).stores }
    {
        self.all[self.of[row]].stores
    }

    pub fn is_against(&self, row: usize) -> bool
        requires { Tabled self.now × (row < 512) }
        ensures { result ≡ (range_of self.now row).against }
    {
        self.all[self.of[row]].against
    }

    /// The way that the row's range goes, where `way` is the way that the counter goes.
    pub fn heading(&self, row: usize, way: u64) -> u64
        requires { Tabled self.now × (row < 512) }
        ensures { result ≡ heading (range_of self.now row) way }
    {
        self.all[self.of[row]].heading(way)
    }

    pub fn stride(&self, row: usize) -> u64
        requires { Tabled self.now × (row < 512) }
        ensures { result ≡ stride_of self.now row }
    {
        self.all[self.of[row]].stride
    }

    /// Where the row's lowest access of `turns` turns lies, once the counter has moved by `done`.
    pub fn address(&self, row: usize, disp: i32, done: Reg, turns: u32, way: u64) -> Option<Addr>
        requires { Tabled self.now × (row < 512) × (1 ≤ turns) × (turns ≤ 1024) }
        ensures {
            (found : Addr)
            → result ≡ Option.some found
            → Addressed self.now turns way done row disp found
        }
    {
        let range = &self.all[self.of[row]];
        let base = Base::Reg { reg: range.start };
        if range.stride == 0 {
            let index = Index::None;
            return Some(Addr { base, index, disp });
        }
        let scale = scale_of(range.stride)?;
        let index = Index::Scaled { reg: done, scale };
        lowest(range, index, disp, turns, way)
    }

    /// The same for items of three lanes, where `thrice` is three times what the counter has moved.
    pub fn address_of_third(
        &self,
        row: usize,
        disp: i32,
        thrice: Reg,
        turns: u32,
        way: u64,
    ) -> Option<Addr>
        requires {
            Tabled self.now
            × (row < 512)
            × (1 ≤ turns)
            × (turns ≤ 1024)
            × (stride_of self.now row % 3 ≡ 0)
        }
        ensures {
            (found : Addr)
            → result ≡ Option.some found
            → Trebled self.now turns way thrice row disp found
        }
    {
        let range = &self.all[self.of[row]];
        let scale = scale_of(range.stride / 3)?;
        let index = Index::Scaled { reg: thrice, scale };
        lowest(range, index, disp, turns, way)
    }

    /// Whether the row's range steps by three lanes of this width, which is 8 or 16 bits.
    pub fn is_third(&self, row: usize, w: Width) -> bool
        requires { Tabled self.now × (row < 512) }
        ensures {
            result ≡ true → (stride_of self.now row ≡ 3 * bytes (width w)) × (bytes (width w) ≤ 2)
        }
    {
        let stride = self.stride(row);
        are_three(stride) && stride == 3 * word::bytes(w) as u64
    }

    /// Whether some range steps by three lanes.
    pub fn any_third(&self) -> bool
        requires { RangesSized self.now }
    {
        for k in 0..self.len {
            if are_three(self.all[k].stride) {
                return true;
            }
        }
        false
    }

    /// Whether a load of the row's range reads the byte at this displacement.
    fn reads(&self, f: &Func, t: &Turn, row: usize, at: i64) -> bool
        requires {
            Found f.now t.now × RangesSized self.now × (row < len_of f.now t.now) × Close at
        }
        ensures { T result → ReadAt f.now t.now self.now row at }
    {
        for other in 0..t.len() {
            if let Inst::Load { w, addr, .. } = t.row(f, other) {
                if self.of[other] == self.of[row] && has_byte(addr, w, at) {
                    return true;
                }
            }
        }
        false
    }

    /// The item that holds what the row loads, if the turn's loads read each of its bytes.
    pub fn item(&self, f: &Func, t: &Turn, row: usize) -> Option<Item>
        requires { Found f.now t.now × RangesSized self.now × (row < len_of f.now t.now) }
        ensures { ItemOf f.now t.now self.now row result }
    {
        let a = access(t.row(f, row))?;
        let range = &self.all[self.of[row]];
        let w = match range.stride {
            2 => Width::W16,
            4 => Width::W32,
            8 => Width::W64,
            _ => return None,
        };
        let stride = word::bytes(w);
        let before = lead(range, a.addr.disp, stride)?;
        if before + word::bytes(a.w) > stride {
            return None;
        }
        let mut k = 0;
        while k < stride {
            if !self.reads(f, t, row, byte_at(a.addr, before, k)) {
                return None;
            }
            k += 1;
        }
        Some(Item { w, before })
    }

    /// Which of its item's three lanes the row loads, if the turn's loads read each byte of the
    /// item.
    pub fn third(&self, f: &Func, t: &Turn, row: usize, w: Width) -> Option<u32>
        requires {
            Found f.now t.now
            × RangesSized self.now
            × (row < len_of f.now t.now)
            × (bytes (width w) ≤ 2)
        }
        ensures { ThirdOf f.now t.now self.now row w result }
    {
        let a = access(t.row(f, row))?;
        let lane = word::bytes(w);
        let before = lead(&self.all[self.of[row]], a.addr.disp, 3 * lane)?;
        if before % lane != 0 || before > 2 * lane {
            return None;
        }
        for k in 0..3 * lane {
            if !self.reads(f, t, row, byte_at(a.addr, before, k)) {
                return None;
            }
        }
        Some(before / lane)
    }

    /// The least displacement of the stores of the range of row `row` that lie in one item with the
    /// displacement `disp` of that row. A store further down starts another item.
    pub fn first_store(&self, f: &Func, t: &Turn, row: usize, disp: i32) -> i32
        requires { Tabled self.now × InTable f.now t.now × (row < 512) }
    {
        let stride = self.stride(row) as i64;
        let mut first = disp;
        for other in 0..t.len() {
            if let Inst::Store { addr, .. } = t.row(f, other) {
                let ahead = disp as i64 - addr.disp as i64;
                if self.of[other] == self.of[row] && addr.disp < first && ahead < stride {
                    first = addr.disp;
                }
            }
        }
        first
    }

    /// Whether two rows have one range.
    pub fn is_along(&self, row: usize, other: usize) -> bool
        requires { Tabled self.now × (row < 512) × (other < 512) }
        ensures { result ≡ true → range_of self.now row ≡ range_of self.now other }
    {
        self.of[row] == self.of[other]
    }

    /// Whether the store in row `s` spares what row `other` of the same range touches, where `way`
    /// is the way that the range goes.
    fn spares(&self, s: usize, a: Touch, other: usize, b: Touch, turns: u32, way: u64) -> bool
        requires { Tabled self.now × (s < 512) × (turns ≤ 1024) × (1 ≤ turns) }
        ensures {
            result ≡ true
            → Spare turns
                (stride_of self.now s)
                way s
                (bytes (width a.w))
                a.addr other
                (bytes (width b.w))
                b.addr b.stores
        }
    {
        let stride = self.stride(s);
        let ahead = ahead_of(a.addr, b.addr, way);
        let width = word::bytes(a.w) as u64;
        let wider = width.max(word::bytes(b.w) as u64);
        let far = (turns as u64 * stride - stride + wider) as i64;
        if ahead >= far || ahead <= -far {
            return true;
        }
        if a.w != b.w {
            return false;
        }
        if b.stores {
            if ahead >= width as i64 {
                return ahead + width as i64 <= stride as i64;
            }
            return ahead <= -(width as i64) && ahead + stride as i64 >= width as i64;
        }
        other < s && ahead + stride as i64 >= width as i64
    }

    /// Whether some range runs against the counter.
    pub fn any_against(&self) -> bool
        requires { RangesSized self.now }
        ensures {
            result ≡ false
            → (k : ℕ) → k < self.now.len
            → (get_or self.now.all k no_range).against ≡ false
        }
    {
        for k in 0..self.len {
            if self.all[k].against {
                return true;
            }
        }
        false
    }

    /// Whether the accesses within each range may run side by side.
    pub fn are_orderly(&self, f: &Func, t: &Turn, turns: u32, way: u64) -> bool
        requires { InTable f.now t.now × RangesSized self.now × (turns ≤ 1024) × (1 ≤ turns) }
        ensures { result ≡ true → Spares f.now t.now self.now turns way }
    {
        if !self.are_still(f, t) {
            return false;
        }
        let s_end = t.len();
        let mut s = 0;
        while s < s_end {
            for other in 0..t.len() {
                if !self.get_along(f, t, s, other, turns, way) {
                    return false;
                }
            }
            s += 1;
        }
        true
    }

    fn get_along(&self, f: &Func, t: &Turn, s: usize, other: usize, turns: u32, way: u64) -> bool
        requires {
            InTable f.now t.now
            × Tabled self.now
            × (turns ≤ 1024)
            × (s < len_of f.now t.now)
            × (other < len_of f.now t.now)
            × (1 ≤ turns)
        }
        ensures { result ≡ true → SparesAt f.now t.now self.now turns way s other }
    {
        let Some(a) = access(t.row(f, s)) else {
            return true;
        };
        let Some(b) = access(t.row(f, other)) else {
            return true;
        };
        if !a.stores || self.of[s] != self.of[other] {
            return true;
        }
        if other == s {
            return word::bytes(a.w) as u64 <= self.stride(s);
        }
        self.spares(s, a, other, b, turns, self.heading(s, way))
    }
}

/// How far the wide loop goes: `all` turns, `turns` at a time, and `way` is the counter's step.
#[derive(Clone, Copy)]
pub struct Trip {
    pub all: Reg,
    pub turns: u32,
    pub way: u64,
}
