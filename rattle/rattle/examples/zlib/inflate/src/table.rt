// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table of what the next bits of the input stand for.

use common::{Bits, Code};

/// Writes `count` literals, and then copies `run` bytes from `number` back.
/// In an entry that only gives a number, `count` is the symbol.
#[derive(Clone, Copy)]
pub struct Step {
    /// The literals, or the mask of the extra bits.
    pub low: u16,
    pub base: u16,
    /// The bits before the extra bits.
    pub before: u16,
    pub count: u8,
    pub run: u8,
}

impl Step {
    #[inline(always)]
    pub fn number(&self, word: u64) -> usize
        requires { self.now.before < 64 }
        ensures { result ≡ specs.number self.now word }
    {
        self.base as usize + (word >> self.before & self.low as u64) as usize
    }
}

/// Symbols that stand for numbers: a base, plus extra bits that follow the code.
#[derive(Clone, Copy)]
pub struct Numbers {
    pub bases: &'static [u16],
    pub extras: &'static [u8],
    ghost fit: { length bases.now ≤ 30 × (length extras.now ≡ length bases.now) × specs.AllLe 13 extras.now },
}

impl Numbers {
    /// The step of a symbol whose extra bits follow `before` others, and all the bits that it takes.
    #[inline(always)]
    pub fn entry(self, symbol: usize, before: usize) -> (Step, u8)
        requires { symbol < length self.bases.now × before ≤ 15 }
        ensures symbol { result.0.count ≡ symbol }
        ensures before { result.0.before ≡ before }
        ensures counts { specs.Counts self.bases.now self.extras.now symbol result.0 result.1 }
    {
        let extra = self.extras[symbol];
        let (low, base) = ((1 << extra) - 1, self.bases[symbol]);
        (
            Step {
                low,
                base,
                before: before as u16,
                count: symbol as u8,
                run: 0,
            },
            before as u8 + extra,
        )
    }
}

/// The total of an entry that only gives a number has this added. Alone, it marks an entry that says nothing.
pub const NUMBER: u8 = 128;

/// Indexed by the next `bits` bits. The bits that each entry takes are kept apart, since the next lookup waits for them.
#[derive(Drop)]
pub struct Table {
    pub code: Code,
    pub bits: usize,
    pub steps: Vec<Step>,
    pub totals: Vec<u8>,
}

impl Table {
    pub fn new(most: usize) -> Table
        requires { most ≤ 12 }
        ensures { specs.HasRoom result most }
    {
        let step = Step {
            low: 0,
            base: 0,
            before: 0,
            count: 0,
            run: 0,
        };
        Table {
            code: Code::new(),
            bits: 0,
            steps: vec![step; 1 << most],
            totals: vec![0; 1 << most],
        }
    }

    pub fn clear(&mut self)
        requires { specs.HasRoom self.old 0 }
        ensures same { specs.SameCode self.old self.new }
        ensures bits { self.new.bits ≡ 0 }
        ensures clear { specs.get_or self.new.totals 0 0 ≡ 128 }
    {
        self.bits = 0;
        self.totals[0] = NUMBER;
    }

    /// Takes one more bit, which no entry depends on.
    pub fn widen(&mut self)
        requires { specs.HasRoom self.old (self.old.bits + 1) }
        ensures same { specs.SameCode self.old self.new }
        ensures bits { self.new.bits ≡ self.old.bits + 1 }
        ensures room { specs.HasRoom self.new self.new.bits }
        ensures entries { specs.SameEntries self.old self.new }
    {
        let size = 1 << self.bits;
        let (from, to) = self.steps.as_mut_slice().split_at_mut(size);
        to.split_at_mut(size).0.copy_from_slice(from);
        let (from, to) = self.totals.as_mut_slice().split_at_mut(size);
        to.split_at_mut(size).0.copy_from_slice(from);
        self.bits += 1;
    }

    pub fn fill(&mut self, numbers: Numbers, bits: usize)
        requires canonical { specs.Canonical self.old.code }
        requires room { specs.HasRoom self.old bits }
        ensures same { specs.SameCode self.old self.new }
        ensures filled { specs.HasNumbers self.new numbers.bases.now numbers.extras.now }
    {
        self.clear();
        'levels: while self.bits < bits {
            self.widen();
            let mut k = self.code.first[self.bits] as usize;
            'symbols: while k < self.code.first[self.bits + 1] as usize {
                let symbol = self.code.sorted[k] as usize;
                if symbol < numbers.bases.len() {
                    let (step, total) = numbers.entry(symbol, self.bits);
                    let at = self.code.words[k] as usize;
                    self.steps[at] = step;
                    self.totals[at] = NUMBER + total;
                }
                k += 1;
            }
        }
    }

    #[inline(always)]
    pub fn mask(&self) -> u64
        requires { self.now.bits ≤ 12 }
        ensures { result ≡ 2 ^ self.now.bits - 1 }
    {
        (1 << self.bits) - 1
    }

    /// The symbol that the bits start with, if it is one of `numbers`.
    #[inline(always)]
    pub fn number(&self, numbers: Numbers, bits: Bits) -> Option<(Step, u8)>
        requires { specs.HasNumbers self.now numbers.bases.now numbers.extras.now }
        ensures {
            (input : List ℕ)
            → specs.Reads input bits 15
            → specs.FindsNumber (specs.lengths_of self.now.code) numbers.bases.now numbers.extras.now
                (specs.num input (specs.position bits)) result
        }
    {
        let at = (bits.word & self.mask()) as usize;
        if self.totals[at] > NUMBER {
            return Some((self.steps[at], self.totals[at] - NUMBER));
        }
        let (symbol, length) = self.code.find(bits.word);
        if length == 0 || symbol >= numbers.bases.len() {
            None
        } else {
            Some(numbers.entry(symbol, length))
        }
    }
}
