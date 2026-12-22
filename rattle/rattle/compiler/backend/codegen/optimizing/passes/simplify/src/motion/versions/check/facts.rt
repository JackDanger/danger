// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which facts hold, line by line.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost {
  from Rattle.simplify.specs.Checks.Versions use
    Among, Anew, Claimed, Clear, Fits, Found, Gains, Informed, Lasts, Learned, Measured, Meet,
    Outlived, Outlives, PastCall, Renewed, Shown, Stepped, Unharmed, Unread, has, living,
    names_memory
};
ghost { from Rattle.versions_theory.specs.Lemmas.Facts use Misses, Spread };
ghost { from Rattle.versions_theory.specs.Versioned use Known };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use of_ℤ as of_z, w64 };

use crate::blocks::depends_on;
use crate::edit;
use crate::edit::Written;
use crate::motion::versions::check::room::{HALF, derives, most_of};
use crate::motion::versions::plan::{AT_ONCE, Claim, FACTS, Fact, Plan};
use crate::walk::memory::address::factor;
use ids::Run;
use machine::{Scale, Width};
use mid::{Addr, Base, Func, Index, Inst, LISTS, Reg, Test};
use mid_func::operand::{same_addr, same_start, same_test};
use support::{run, word};

/// The facts of a loop, and which of them hold.
#[derive(Clone, Copy)]
pub struct Alive {
    pub set: Run,
    pub on: [bool; AT_ONCE],
}

fn has(mask: u64, k: usize) -> bool
    requires { k < 64 }
    ensures { result ≡ has mask k }
{
    (mask >> k) % 2 == 1
}

fn reads(fact: Fact, r: Reg) -> bool
    ensures { result ≡ false → Unread fact r }
{
    match fact {
        Fact::Nothing => false,
        Fact::Readable { at, .. } => depends_on(at, r),
        Fact::Held { at, by, .. } => depends_on(at, r) || by.id == r.id,
        Fact::Apart { at, from, .. } => depends_on(at, r) || depends_on(from, r),
        Fact::Tested { .. } => true,
        Fact::Most { of, .. } => of.id == r.id,
        Fact::Room { of, space } => of.id == r.id || space.turns.id == r.id,
        Fact::Flip { dst, of, .. } => dst.id == r.id || of.id == r.id,
        Fact::Above { dst, of } => dst.id == r.id || of.id == r.id,
        Fact::Same { one, other } => one.id == r.id || other.id == r.id,
        Fact::Is { of, .. } => of.id == r.id,
        Fact::Ahead { dst, of, .. } => dst.id == r.id || of.id == r.id,
    }
}

fn names_memory(fact: Fact) -> bool
    ensures { result ≡ names_memory fact }
{
    matches!(fact, Fact::Readable { .. } | Fact::Held { .. })
}

/// Whether a call with these results leaves the fact alone.
fn is_unharmed(f: &Func, results: Run, fact: Fact) -> bool
    requires { Sized f.now }
    ensures { T result → Unharmed f.now results fact }
{
    if names_memory(fact) {
        return false;
    }
    if !run::within(results, LISTS) {
        return false;
    }
    for k in 0..results.len {
        if reads(fact, f.results[(results.first + k) as usize]) {
            return false;
        }
    }
    true
}

pub fn disp_of(at: Addr) -> u64
    ensures { result ≡ of_z w64 at.disp }
{
    word::unsigned(at.disp as i64)
}

/// Whether the line makes the fact true.
fn gains(inst: &Inst, fact: Fact) -> bool
    ensures { T result → Gains inst.now fact }
{
    match *inst {
        Inst::Load { w, dst, addr: at } => {
            if depends_on(at, dst) {
                return false;
            }
            if is_same(fact, Fact::Readable { w, at }) {
                return true;
            }
            is_same(fact, Fact::Held { w, at, by: dst })
        }
        Inst::Store { w, addr: at, .. } => is_same(fact, Fact::Readable { w, at }),
        _ => false,
    }
}

/// Whether the bytes lie at a known distance from the word, clear of it.
pub fn is_beside(written: Addr, len: u32, w: Width, at: Addr) -> bool
    requires { 0 < len }
    ensures { T result → (K : Known) → Misses K written len w at }
{
    let off = word::sub(disp_of(written), disp_of(at));
    let far = word::add(off, (len - 1) as u64);
    same_start(written, at) && word::bytes(w) as u64 + (len - 1) as u64 <= far
}

/// Whether the `len` bytes at `at` are among the `span` bytes at `from`.
pub fn lies_in(at: Addr, len: u32, from: Addr, span: u32) -> bool
    ensures { T result → Among at len from span }
{
    let off = word::sub(disp_of(at), disp_of(from));
    same_start(at, from) && off <= span as u64 && off + len as u64 <= span as u64
}

/// The same address, with its two registers in each other's place.
pub fn turned(at: Addr) -> Option<Addr>
    ensures { IfSome result (Meet at) }
{
    let Base::Reg { reg: base } = at.base else {
        return None;
    };
    let Index::Scaled { reg, scale } = at.index else {
        return None;
    };
    let Scale::X1 = scale else {
        return None;
    };
    let mut other = at;
    other.base = Base::Reg { reg };
    other.index = Index::Scaled { reg: base, scale };
    Some(other)
}

impl Alive {
    pub fn claimed(claim: &Claim) -> Option<Alive>
        ensures { Claimed claim.now result }
    {
        if claim.set.len as usize > AT_ONCE || !run::within(claim.set, FACTS) {
            return None;
        }
        let mut on = [false; AT_ONCE];
        for k in 0..claim.set.len as usize {
            on[k] = has(claim.mask, k);
        }
        Some(Alive { set: claim.set, on })
    }

    /// Whether all that is claimed holds.
    pub fn shows(&self, claim: &Claim) -> bool
        requires { Fits self.now }
        ensures { T result → Shown self.now claim.now }
    {
        if claim.mask == 0 {
            return true;
        }
        if claim.set.first != self.set.first || claim.set.len != self.set.len {
            return false;
        }
        for k in 0..self.set.len as usize {
            if has(claim.mask, k) && !self.on[k] {
                return false;
            }
        }
        true
    }

    /// Whether the bytes are among the `size` bytes at `at` by what is known of their index.
    fn spreads_in(&self, plan: &Plan, written: Addr, len: u32, at: Addr, size: u32) -> bool
        requires { Fits self.now }
        ensures { T result → Spread (living plan.now self.now) written len at size }
    {
        let Index::Scaled { reg, scale } = written.index else {
            return false;
        };
        let Some(top) = most_of(self, plan, reg) else {
            return false;
        };
        if top > HALF {
            return false;
        }
        let all = top * factor(scale) + len as u64;
        if all > HALF {
            return false;
        }
        let mut start = written;
        start.index = Index::None;
        lies_in(start, all as u32, at, size)
    }

    /// Whether fact `k` shows that the bytes miss the word.
    fn parts(&self, plan: &Plan, k: usize, written: Addr, len: u32, w: Width, word: Addr) -> bool
        requires { Fits self.now × (k < self.now.set.len) × (0 < len) }
        ensures { T result → Clear plan.now self.now written len w word }
    {
        let Fact::Apart {
            at,
            len: size,
            from,
            span,
        } = plan.facts[self.set.first as usize + k]
        else {
            return false;
        };
        if !self.on[k] || !lies_in(word, word::bytes(w), from, span) {
            return false;
        }
        if lies_in(written, len, at, size) {
            return true;
        }
        self.spreads_in(plan, written, len, at, size)
    }

    fn is_tested(&self, plan: &Plan, written: Addr, len: u32, w: Width, word: Addr) -> bool
        requires { Fits self.now × (0 < len) }
        ensures { T result → Clear plan.now self.now written len w word }
    {
        for k in 0..self.set.len as usize {
            if self.parts(plan, k, written, len, w, word) {
                return true;
            }
        }
        false
    }

    fn misses(&self, plan: &Plan, written: Addr, len: u32, w: Width, word: Addr) -> bool
        requires { Fits self.now }
        ensures { T result → Clear plan.now self.now written len w word }
    {
        if len == 0 {
            return false;
        }
        if is_beside(written, len, w, word) {
            return true;
        }
        if self.is_tested(plan, written, len, w, word) {
            return true;
        }
        match turned(written) {
            Some(other) => self.is_tested(plan, other, len, w, word),
            None => false,
        }
    }

    /// Whether the fact stands after a write of these bytes.
    fn outlives(&self, plan: &Plan, fact: Fact, written: Addr, len: u32) -> bool
        requires { Fits self.now }
        ensures { T result → Outlives plan.now self.now fact written len }
    {
        match fact {
            Fact::Held { w, at, .. } => self.misses(plan, written, len, w, at),
            _ => true,
        }
    }

    /// Whether fact `k` holds after the line, which is no call.
    fn lasts(&self, plan: &Plan, k: usize, inst: &Inst) -> bool
        requires { Fits self.now × (k < self.now.set.len) }
        ensures { T result → Lasts plan.now self.now k inst.now }
    {
        let fact = plan.facts[self.set.first as usize + k];
        if gains(inst, fact) {
            return true;
        }
        if derives(self, plan, inst, fact) {
            return true;
        }
        if !self.on[k] {
            return false;
        }
        match *inst {
            Inst::Nop => true,
            Inst::Store { w, addr, .. } => self.outlives(plan, fact, addr, word::bytes(w)),
            Inst::Copy { dst, len, .. } => self.outlives(plan, fact, dst, len),
            _ => match edit::written_by(inst) {
                Written::One { dst } => !reads(fact, dst),
                Written::None | Written::Many { .. } => false,
            },
        }
    }

    pub fn step(&self, plan: &Plan, inst: &Inst) -> Alive
        requires { Fits self.now }
        ensures { Stepped plan.now self.now inst.now result }
    {
        let mut on = [false; AT_ONCE];
        for k in 0..self.set.len as usize {
            on[k] = self.lasts(plan, k, inst);
        }
        Alive { set: self.set, on }
    }

    fn outlives_call(&self, plan: &Plan, k: usize, f: &Func, results: Run) -> bool
        requires { Fits self.now × (k < self.now.set.len) × Sized f.now }
        ensures { T result → Outlived plan.now self.now f.now results k }
    {
        if !self.on[k] {
            return false;
        }
        is_unharmed(f, results, plan.facts[self.set.first as usize + k])
    }

    /// After a call that writes these results.
    pub fn past_call(&self, plan: &Plan, f: &Func, results: Run) -> Alive
        requires { Fits self.now × Sized f.now }
        ensures { PastCall plan.now self.now f.now results result }
    {
        let mut on = [false; AT_ONCE];
        for k in 0..self.set.len as usize {
            on[k] = self.outlives_call(plan, k, f, results);
        }
        Alive { set: self.set, on }
    }

    /// Whether the fact is one that holds.
    pub fn finds(&self, plan: &Plan, wanted: Fact) -> bool
        requires { Fits self.now }
        ensures { T result → Found plan.now self.now wanted }
    {
        for k in 0..self.set.len as usize {
            if self.on[k] && is_same(plan.facts[self.set.first as usize + k], wanted) {
                return true;
            }
        }
        false
    }

    fn is_renewed(&self, plan: &Plan, k: usize, w: Width, at: Addr, by: Reg) -> bool
        requires { Fits self.now × (k < self.now.set.len) }
        ensures { T result → Anew plan.now self.now w at by k }
    {
        let fact = plan.facts[self.set.first as usize + k];
        if is_same(fact, Fact::Held { w, at, by }) {
            return !depends_on(at, by);
        }
        if !self.on[k] {
            return false;
        }
        !reads(fact, by)
    }

    /// What holds once `by` takes the word at the address.
    pub fn renewed(&self, plan: &Plan, w: Width, at: Addr, by: Reg) -> Alive
        requires { Fits self.now }
        ensures { Renewed plan.now self.now w at by result }
    {
        let mut on = [false; AT_ONCE];
        for k in 0..self.set.len as usize {
            on[k] = self.is_renewed(plan, k, w, at, by);
        }
        Alive { set: self.set, on }
    }

    fn is_learned(&self, plan: &Plan, k: usize, test: Test, out: bool) -> bool
        requires { Fits self.now × (k < self.now.set.len) }
        ensures { T result → Learned plan.now self.now test out k }
    {
        if self.on[k] {
            return true;
        }
        is_same(
            plan.facts[self.set.first as usize + k],
            Fact::Tested { test, out },
        )
    }

    /// What holds where the test came out so.
    pub fn informed(&self, plan: &Plan, test: Test, out: bool) -> Alive
        requires { Fits self.now }
        ensures { Informed plan.now self.now test out result }
    {
        let mut on = [false; AT_ONCE];
        for k in 0..self.set.len as usize {
            on[k] = self.is_learned(plan, k, test, out);
        }
        Alive { set: self.set, on }
    }

    /// What holds, and fact `k`.
    pub fn with(&self, k: usize) -> Alive
        requires { Fits self.now × (k < self.now.set.len) }
        ensures { Measured self.now k result }
    {
        let mut on = self.on;
        on[k] = true;
        Alive { set: self.set, on }
    }
}

/// Compares the facts that are looked for.
fn is_same(a: Fact, b: Fact) -> bool
    ensures { T result → a ≡ b }
{
    match (a, b) {
        (Fact::Readable { w, at }, Fact::Readable { w: x, at: other }) => {
            w == x && same_addr(at, other)
        }
        (
            Fact::Held { w, at, by },
            Fact::Held {
                w: x,
                at: other,
                by: r,
            },
        ) => w == x && same_addr(at, other) && by.id == r.id,
        (Fact::Tested { test, out }, Fact::Tested { test: t, out: o }) => {
            out == o && same_test(test, t)
        }
        (Fact::Above { dst, of }, Fact::Above { dst: d, of: o }) => dst.id == d.id && of.id == o.id,
        (Fact::Same { one, other }, Fact::Same { one: x, other: y }) => {
            one.id == x.id && other.id == y.id
        }
        (Fact::Is { of, bits }, Fact::Is { of: o, bits: n }) => of.id == o.id && bits == n,
        _ => false,
    }
}
