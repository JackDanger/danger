// Modified by Anthropic, 2026-12-13

//! A table of the symbol that the next bits of the input start with.

use common::{Bits, Code};

/// So many bits index the root, and the next four a subtable.
const ROOT_BITS: usize = 11;
const ROOT: usize = 2048;
const SUB: usize = 16;

/// The symbol where no code is. Those above are `LINK` plus the number of a subtable.
const NOTHING: u16 = 511;
const LINK: u16 = 512;

#[derive(Clone, Copy)]
pub struct Entry {
    /// The bits of the code with the extra bits, and without.
    pub total: u8,
    pub before: u8,
    pub symbol: u16,
}

const EMPTY: Entry = Entry {
    total: 0,
    before: 0,
    symbol: NOTHING,
};

/// The symbols from `first` on stand for numbers: a base, plus extra bits that follow the code.
#[derive(Clone, Copy)]
pub struct Numbers {
    pub first: usize,
    pub bases: &'static [u16],
    pub extras: &'static [u8],
    ghost fit: { specs.AllLe 13 extras.now },
}

impl Numbers {
    #[inline(always)]
    fn entry(self, symbol: u16, before: usize) -> Entry
        requires { before ≤ 15 }
        ensures code { (result.symbol ≡ symbol) × (result.before ≡ before) }
        ensures totals { specs.Totals self.first self.extras.now result }
    {
        let (at, first) = (symbol as usize, self.first);
        let extra = if first <= at && at - first < self.extras.len() {
            self.extras[at - first]
        } else {
            0
        };
        Entry {
            total: before as u8 + extra,
            before: before as u8,
            symbol,
        }
    }

    #[inline(always)]
    pub fn number(self, entry: Entry, word: u64) -> usize
        requires known { self.first ≤ entry.symbol × entry.symbol < self.first + length self.bases.now }
        requires totals { specs.Totals self.first self.extras.now entry }
        ensures { result ≡ specs.number self.first self.bases.now self.extras.now entry word }
    {
        let extra = (word & ((1 << entry.total) - 1)) >> entry.before;
        self.bases[entry.symbol as usize - self.first] as usize + extra as usize
    }
}

#[derive(Drop)]
pub struct Table {
    pub code: Code,
    pub root: [Entry; ROOT],
    pub subs: [[Entry; SUB]; 288],
}

impl Table {
    pub fn new() -> Table {
        Table {
            code: Code::new(),
            root: [EMPTY; ROOT],
            subs: [[EMPTY; SUB]; 288],
        }
    }

    pub fn fill(&mut self, numbers: Numbers)
        requires { specs.Canonical self.old.code }
        ensures same { self.new.code ≡ self.old.code }
        ensures filled { specs.Filled self.new numbers.first numbers.extras.now }
    {
        let (code, root, subs) = (&self.code, &mut self.root, &mut self.subs);
        let mut k = fill_root(code, numbers, root);
        let (mut bits, mut count) = (ROOT_BITS + 1, 0);
        'levels: while bits <= 15 {
            'symbols: while k < code.first[bits + 1] as usize {
                let word = code.words[k] as usize;
                count = link(root, subs, word % ROOT, count);
                let sub = root[word % ROOT].symbol;
                if sub >= LINK {
                    let entry = numbers.entry(code.sorted[k], bits);
                    fill_slots(
                        &mut subs[(sub - LINK) as usize],
                        word / ROOT,
                        1 << (bits - ROOT_BITS),
                        1 << (15 - bits),
                        entry,
                    );
                }
                k += 1;
            }
            bits += 1;
        }
    }

    #[inline(always)]
    pub fn look(&self, bits: Bits) -> Entry
        ensures some { result ≡ specs.root_at self.now.root bits.word }
        ensures next {
            (input : List ℕ) → specs.Reads input bits 11 → result ≡ specs.root_at self.now.root (specs.next input bits)
        }
    {
        self.root[(bits.word % ROOT as u64) as usize]
    }

    /// The symbol that the bits start with, from the root's entry for them.
    #[inline(always)]
    pub fn follow(&self, entry: Entry, bits: Bits) -> Entry
        requires { entry.symbol < 512 + 288 }
        ensures {
            (input extras : List ℕ) (first : ℕ)
            → specs.Filled self.now first extras
            → specs.Reads input bits 15
            → entry ≡ specs.root_at self.now.root (specs.next input bits)
            → specs.Finds self.now first extras (specs.next input bits) result
        }
    {
        if entry.symbol < LINK {
            return entry;
        }
        self.subs[(entry.symbol - LINK) as usize][(bits.word / ROOT as u64 % SUB as u64) as usize]
    }
}

/// The short codes, a length at a time. It gives the place after them in `code.sorted`.
fn fill_root(code: &Code, numbers: Numbers, root: &mut [Entry; ROOT]) -> usize
    requires { specs.Canonical code.now }
    ensures past { specs.get_or code.now.first 12 0 ≤ result }
    ensures says { specs.Sound (specs.lengths_of code.now) numbers.first numbers.extras.now result 11 root.new }
{
    root[0] = EMPTY;
    let (mut bits, mut k) = (0, code.first[1] as usize);
    'levels: while bits < ROOT_BITS {
        widen(root, bits);
        bits += 1;
        'symbols: while k < code.first[bits + 1] as usize {
            root[code.words[k] as usize] = numbers.entry(code.sorted[k], bits);
            k += 1;
        }
    }
    k
}

/// Takes one more bit, which no entry depends on.
fn widen(root: &mut [Entry], bits: usize)
    requires { bits < 11 × (length root.old ≡ 2048) }
    ensures { (x : ℕ) → specs.entry_at root.new (x % 2 ^ (bits + 1)) ≡ specs.entry_at root.old (x % 2 ^ bits) }
{
    let size = 1 << bits;
    let (from, to) = root.split_at_mut(size);
    to.split_at_mut(size).0.copy_from_slice(from);
}

/// Gives an empty place the subtable after the first `count`.
fn link(root: &mut [Entry; ROOT], subs: &mut [[Entry; SUB]; 288], at: usize, count: usize) -> usize
    requires { at < 2048 × count < 288 }
    ensures few { result ≤ count + 1 }
    ensures taken { (specs.entry_at root.new at).symbol ≢ 511 }
    ensures keeps {
        (ls extras : List ℕ) (first k : ℕ)
        → specs.Linked ls first extras k count root.old subs.old
        → specs.Linked ls first extras k result root.new subs.new
    }
{
    if root[at].symbol != NOTHING {
        return count;
    }
    root[at] = Entry {
        total: 0,
        before: 0,
        symbol: LINK + count as u16,
    };
    subs[count] = [EMPTY; SUB];
    count + 1
}

/// Writes the entry into the `count` slots that a long code owns.
fn fill_slots(
    slots: &mut [Entry; SUB],
    mut base: usize,
    stride: usize,
    mut count: usize,
    entry: Entry,
)
    requires { base < stride × specs.Divides stride count }
    ensures { specs.Owns entry base stride 16 slots.old slots.new }
{
    'slots: while count > 0 {
        slots[base] = entry;
        (base, count) = (base + stride, count - 1);
    }
}
