// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A list of values as code: a product and a sum, or bits packed in up to four words.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.types use Operand };
ghost {
  from Rattle.simplify.specs.Walk.Lookup use
    ChainIn, Emitted, FormOk, Keyed, SharedIn, key_of, read_of
};
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Both as Both_, Live, Valued, WalkOk, out_of, values_of, word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith;
use crate::walk::deciding::lookup::arms::Shared;
use crate::walk::deciding::lookup::chain::Chain;
use crate::walk::state::{Dest, Walk, held};
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, Operand, Test};
use mid_func::operand::{imm, reg};
use support::word;

const WORDS: usize = 4;

#[derive(Clone, Copy)]
enum Rule {
    /// `start + step * key`
    Linear { start: u64, step: u64 },
    /// Each value has 2^log bits of a word, from bit `key << log` modulo 64.
    Packed { log: u64 },
}

/// The keys below `end` follow the rule, and the others pick `above`.
#[derive(Drop)]
pub struct Form {
    pub end: u64,
    above: u64,
    rule: Rule,
    words: [u64; WORDS],
}

fn is_linear(values: &[u64], len: usize) -> bool
    requires { (2 ≤ len) × (len ≤ length values.now) }
{
    let step = word::sub(values[1], values[0]);
    for i in 1..len {
        if word::sub(values[i], values[i - 1]) != step {
            return false;
        }
    }
    true
}

/// The least log such that each value fits 2^log bits.
fn log_of_bits(values: &[u64], len: usize) -> u64
    requires { len ≤ length values.now }
    ensures { result ≤ 6 }
{
    let mut all = 0;
    for i in 0..len {
        all |= values[i];
    }
    let mut log = 0;
    while log < 6 && all >> (1u64 << log) != 0 {
        log += 1;
    }
    log
}

impl Form {
    pub fn new() -> Form {
        Form {
            end: 0,
            above: 0,
            rule: Rule::Packed { log: 0 },
            words: [0; WORDS],
        }
    }

    /// Returns whether the values of the chain's keys have a form.
    pub fn fit(&mut self, values: &[u64], c: &Chain) -> bool
        requires { (length values.now ≡ 256) × (c.now.len ≤ 256) × (c.now.base + 256 < 2 ^ 64) }
        ensures { T result → FormOk self.new }
    {
        if c.len < 2 {
            return false;
        }
        self.above = values[c.len - 1];
        let mut len = c.len;
        while c.is_open && len > 2 && values[len - 1] == self.above {
            len -= 1;
        }
        self.end = c.base + len as u64;
        if is_linear(values, len) {
            let step = word::sub(values[1], values[0]);
            let start = word::sub(values[0], word::mul(step, c.base));
            self.rule = Rule::Linear { start, step };
            return true;
        }
        let log = log_of_bits(values, len);
        if log == 6 || (len as u64) << log > 64 * WORDS as u64 {
            return false;
        }
        self.rule = Rule::Packed { log };
        for i in 0..len {
            let bit = (((c.base + i as u64) % 64) << log) % 64;
            self.words[((i as u64) << log) as usize / 64] |= values[i] << bit;
        }
        true
    }
}

fn number(bits: u64) -> Operand
    ensures { (result ≡ Operand.Imm bits) × (bits < 2 ^ 64) }
{
    imm(bits)
}

fn wide(w: &mut Walk, op: BinOp, a: Operand, b: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) a × Live (out_of w.old) b }
    ensures { Valued w.old w.new Dest.Fresh (Both_ a b) (word_of (On Size.S64 op a b)) result }
{
    arith::bin(w, Dest::Fresh, op, Size::S64, a, b)
}

/// `yes` where the key is below the bound, else the constant.
fn if_below(w: &mut Walk, c: &Chain, bound: u64, yes: Operand, bits: u64) -> Operand
    requires { WalkOk w.old × (c.now.key.id < (out_of w.old).nregs) × Live (out_of w.old) yes }
    ensures { Keyed w.old w.new (key_of c.now ∷ yes ∷ []) (key_of c.now) result }
{
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(c.key),
        rhs: imm(bound),
    };
    let k = w
        .t
        .values
        .known_of(yes)
        .join(w.t.values.known_of(imm(bits)));
    let yes = held(w, yes);
    let no = held(w, imm(bits));
    let dst = w.target(Dest::Fresh);
    w.define(Inst::Select { test, dst, yes, no }, dst, k)
}

/// `word` where the key is below `first`, and else word `n` of the form.
fn with_word(w: &mut Walk, c: &Chain, form: &Form, word: Operand, n: usize, first: u64) -> Operand
    requires {
        WalkOk w.old × (c.now.key.id < (out_of w.old).nregs) × Live (out_of w.old) word × (n < 4)
    }
    ensures { Keyed w.old w.new (key_of c.now ∷ word ∷ []) (key_of c.now) result }
{
    if first >= form.end {
        return word;
    }
    if_below(w, c, first, word, form.words[n])
}

fn unpacked(w: &mut Walk, c: &Chain, form: &Form, log: u64) -> Operand
    requires { WalkOk w.old × ChainIn (out_of w.old) c.now × (log < 6) }
    ensures { Emitted w.old w.new (key_of c.now ∷ []) result }
{
    let each = 64 >> log;
    let mut word = number(form.words[0]);
    for n in 1..WORDS {
        word = with_word(w, c, form, word, n, c.base + n as u64 * each);
    }
    let count = wide(w, BinOp::Shl, reg(c.key), imm(log));
    let shifted = wide(w, BinOp::Shr, word, count);
    wide(w, BinOp::And, shifted, number((1u64 << (1u64 << log)) - 1))
}

fn linear(w: &mut Walk, c: &Chain, start: u64, step: u64) -> Operand
    requires { WalkOk w.old × ChainIn (out_of w.old) c.now }
    ensures { Emitted w.old w.new (key_of c.now ∷ []) result }
{
    if step == u64::MAX {
        return wide(w, BinOp::Sub, imm(start), reg(c.key));
    }
    let scaled = wide(w, BinOp::Mul, reg(c.key), imm(step));
    wide(w, BinOp::Add, scaled, imm(start))
}

fn by_rule(w: &mut Walk, c: &Chain, form: &Form) -> Operand
    requires { WalkOk w.old × ChainIn (out_of w.old) c.now × FormOk form.now }
    ensures { Emitted w.old w.new (key_of c.now ∷ []) result }
{
    let rule = form.rule;
    match rule {
        Rule::Linear { start, step } => linear(w, c, start, step),
        Rule::Packed { log } => unpacked(w, c, form, log),
    }
}

pub fn emit(w: &mut Walk, c: &Chain, form: &Form) -> Operand
    requires { WalkOk w.old × ChainIn (out_of w.old) c.now × FormOk form.now }
    ensures { Emitted w.old w.new (key_of c.now ∷ []) result }
{
    let below = by_rule(w, c, form);
    if c.is_open {
        if_below(w, c, form.end, below, form.above)
    } else {
        below
    }
}

pub fn apply(w: &mut Walk, shared: Shared, picked: Operand) -> Operand
    requires { WalkOk w.old × SharedIn w.old.f.now shared × Live (out_of w.old) picked }
    ensures { Emitted w.old w.new (picked ∷ read_of (values_of w.old) shared) result }
{
    match shared {
        Shared::Nothing => picked,
        Shared::Shift { op, lhs, mask } => {
            let named = w.t.values.names[lhs.id as usize];
            let shifted = wide(w, op, reg(named), picked);
            wide(w, BinOp::And, shifted, imm(mask))
        }
    }
}
