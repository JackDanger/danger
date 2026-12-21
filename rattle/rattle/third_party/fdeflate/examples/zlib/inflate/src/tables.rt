// Modified by Anthropic, 2026-12-14

//! The tables of a block's two codes. An entry of the first may be two literals, or a whole match.

use common::{Code, fixed_distances, fixed_lengths};
use crate::table::{NUMBER, Numbers, Step, Table};

static LENGTH_BASES: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
static LENGTH_EXTRAS: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
static DISTANCE_BASES: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
static DISTANCE_EXTRAS: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

#[inline(always)]
pub fn lengths() -> Numbers
    ensures { (result.bases.now ≡ specs.length_bases) × (result.extras.now ≡ specs.length_extras) }
{
    Numbers {
        bases: &LENGTH_BASES,
        extras: &LENGTH_EXTRAS,
    }
}

#[inline(always)]
pub fn distances() -> Numbers
    ensures { (result.bases.now ≡ specs.distance_bases) × (result.extras.now ≡ specs.distance_extras) }
{
    Numbers {
        bases: &DISTANCE_BASES,
        extras: &DISTANCE_EXTRAS,
    }
}

/// The longest match that is one step.
const SHORT: usize = 32;

/// A step of literals also copies, to no effect, from this far back or one more, which is clear of the last stores.
pub const AWAY: usize = 128;

#[inline(always)]
pub fn literals(low: u16, count: u8) -> Step
    ensures { result ≡ specs.literals low count }
{
    Step {
        low,
        base: AWAY as u16,
        before: 63,
        count,
        run: 0,
    }
}

/// The length of a short match, with the bits that spell it.
#[derive(Clone, Copy)]
struct Run {
    word: u32,
    bits: u8,
    bytes: u8,
}

/// The literals whose codes have `bits` bits. It gives the place after them in `code.sorted`.
#[inline(always)]
fn put_literals(code: &Code, bits: usize, steps: &mut [Step], totals: &mut [u8]) -> usize
    requires canonical { specs.Canonical code.now }
    requires room { specs.Indexed bits steps.old totals.old }
    requires some { 1 ≤ bits }
    ensures end { specs.EndsLiterals code.now bits result }
    ensures keeps {
        (ds : List ℕ)
        → specs.Sound (specs.Entry (specs.lengths_of code.now) ds) bits steps.old totals.old
        → specs.Sound (specs.Entry (specs.lengths_of code.now) ds) bits steps.new totals.new
    }
{
    let mut k = code.first[bits] as usize;
    while k < code.first[bits + 1] as usize && code.sorted[k] < 256 {
        let at = code.words[k] as usize;
        steps[at] = literals(code.sorted[k], 1);
        totals[at] = bits as u8;
        k += 1;
    }
    k
}

/// The lengths whose codes have `bits` bits. It adds the short ones to the first `count` runs.
#[inline(always)]
fn put_lengths(
    code: &Code,
    bits: usize,
    from: usize,
    runs: &mut [Run; SHORT],
    mut count: usize,
    steps: &mut [Step],
    totals: &mut [u8],
) -> usize
    requires canonical { specs.Canonical code.now }
    requires room { specs.Indexed bits steps.old totals.old }
    requires some { 1 ≤ bits }
    requires from { specs.EndsLiterals code.now bits from }
    requires runs { specs.AreRuns (specs.lengths_of code.now) runs.old count }
    ensures runs { specs.AreRuns (specs.lengths_of code.now) runs.new result }
    ensures keeps {
        (ds : List ℕ)
        → specs.Sound (specs.Entry (specs.lengths_of code.now) ds) bits steps.old totals.old
        → specs.Sound (specs.Entry (specs.lengths_of code.now) ds) bits steps.new totals.new
    }
{
    let mut k = from;
    'symbols: while k < code.first[bits + 1] as usize {
        let symbol = code.sorted[k] as usize;
        if 256 < symbol && symbol < 286 {
            let at = code.words[k] as usize;
            let (step, total) = lengths().entry(symbol - 257, bits);
            prove! { specs.Number specs.length_bases specs.length_extras (specs.lengths_of code.now) 257 at step total };
            steps[at] = step;
            totals[at] = NUMBER + total;
            let mut extra = 0;
            'runs: while extra <= step.low && step.base + extra <= SHORT as u16 && count < SHORT {
                let word = at as u32 + ((extra as u32) << bits);
                runs[count] = Run {
                    word,
                    bits: total,
                    bytes: (step.base + extra) as u8,
                };
                count += 1;
                extra += 1;
            }
        }
        k += 1;
    }
    count
}

/// Each literal of `a` bits, followed by each of `b` bits.
#[inline(always)]
fn put_pairs(
    code: &Code,
    a: usize,
    a_end: usize,
    b: usize,
    b_end: usize,
    steps: &mut [Step],
    totals: &mut [u8],
)
    requires canonical { specs.Canonical code.now }
    requires room { specs.Indexed (a + b) steps.old totals.old }
    requires some { 1 ≤ a × 1 ≤ b }
    requires ends { specs.EndsLiterals code.now a a_end × specs.EndsLiterals code.now b b_end }
    ensures keeps {
        (ds : List ℕ)
        → specs.Sound (specs.Entry (specs.lengths_of code.now) ds) (a + b) steps.old totals.old
        → specs.Sound (specs.Entry (specs.lengths_of code.now) ds) (a + b) steps.new totals.new
    }
{
    let mut j = code.first[b] as usize;
    'second: while j < b_end {
        let (high, second) = ((code.words[j] as usize) << a, code.sorted[j] << 8);
        let mut i = code.first[a] as usize;
        'first: while i < a_end {
            let at = high + code.words[i] as usize;
            steps[at] = literals(second + code.sorted[i], 2);
            totals[at] = (a + b) as u8;
            i += 1;
        }
        j += 1;
    }
}

/// The run with each distance whose code brings it to `bits` bits, unless the match may overlap itself.
#[inline(always)]
fn put_matches(back: &Code, run: Run, bits: usize, steps: &mut [Step], totals: &mut [u8])
    requires canonical { specs.Canonical back.now }
    requires room { specs.Indexed bits steps.old totals.old }
    requires fits { run.bits < bits × run.word < 2 ^ run.bits }
    ensures keeps {
        (ls : List ℕ)
        → specs.IsRun ls run
        → specs.Sound (specs.Entry ls (specs.lengths_of back.now)) bits steps.old totals.old
        → specs.Sound (specs.Entry ls (specs.lengths_of back.now)) bits steps.new totals.new
    }
{
    let rest = bits - run.bits as usize;
    let mut j = back.first[rest + 1] as usize;
    while j > back.first[rest] as usize {
        j -= 1;
        let symbol = back.sorted[j] as usize;
        if symbol < 30 {
            let (step, total) = distances().entry(symbol, bits);
            if step.base < run.bytes as u16 {
                return;
            }
            let at = run.word as usize + ((back.words[j] as usize) << run.bits);
            steps[at] = Step {
                low: step.low,
                base: step.base,
                before: step.before,
                count: 0,
                run: run.bytes,
            };
            totals[at] = total;
        }
    }
}

fn fill(main: &mut Table, back: &Code, most: usize)
    requires canonical { specs.Canonical main.old.code × specs.Canonical back.now }
    requires room { specs.HasRoom main.old most }
    ensures same { specs.SameCode main.old main.new }
    ensures filled { specs.HasEntries main.new (specs.lengths_of back.now) }
{
    let mut ends = [0; 16];
    let mut runs = [Run {
        word: 0,
        bits: 0,
        bytes: 0,
    }; SHORT];
    let mut count = 0;
    main.clear();
    'levels: while main.bits < most {
        main.widen();
        let (code, bits) = (&main.code, main.bits);
        let (steps, totals) = (main.steps.as_mut_slice(), main.totals.as_mut_slice());
        ends[bits] = put_literals(code, bits, steps, totals);
        count = put_lengths(code, bits, ends[bits], &mut runs, count, steps, totals);
        let mut a = 1;
        'pairs: while a < bits {
            if (code.first[a] as usize) < ends[a] {
                put_pairs(code, a, ends[a], bits - a, ends[bits - a], steps, totals);
            }
            a += 1;
        }
        let mut n = 0;
        'matches: while n < count {
            if (runs[n].bits as usize) < bits {
                put_matches(back, runs[n], bits, steps, totals);
            }
            n += 1;
        }
    }
}

#[derive(Drop)]
pub struct Tables {
    pub main: Table,
    pub back: Table,
    /// The most bits that index `main`. It is two less for `back`.
    pub most: usize,
}

impl Tables {
    /// As large as an input of `size` bytes repays.
    pub fn new(size: usize) -> Tables
        ensures { specs.Kept result }
    {
        let most = if size < 500 {
            9
        } else if size < 1500 {
            10
        } else if size < 4000 {
            11
        } else {
            12
        };
        Tables {
            main: Table::new(most),
            back: Table::new(most - 2),
            most,
        }
    }

    /// False if the format doesn't allow the codes. `back` takes up to `bits` bits.
    pub fn set(&mut self, lengths: &[u8], back_lengths: &[u8], bits: usize) -> bool
        requires kept { specs.Kept self.old }
        requires few { 256 < length lengths.now × length lengths.now ≤ 288 × length back_lengths.now ≤ 288 }
        requires short { specs.AllLe 15 lengths.now × specs.AllLe 15 back_lengths.now }
        ensures kept { specs.Kept self.new }
        ensures allowed { result ≡ (specs.literals_do lengths.now && specs.distances_do back_lengths.now) }
        ensures ready { result ≡ true → specs.ReadyFor self.new lengths.now back_lengths.now }
    {
        let (code, back) = (&mut self.main.code, &mut self.back.code);
        code.set(lengths);
        back.set(back_lengths);
        if !(code.is_whole() || code.is_lone()) || lengths[256] == 0 {
            return false;
        }
        if !(back.is_whole() || back.is_lone() || back.is_codeless()) {
            return false;
        }
        let bits = bits.min(self.most - 2);
        self.back.fill(distances(), bits);
        fill(&mut self.main, &self.back.code, bits + 2);
        true
    }

    pub fn fixed(size: usize) -> Tables
        ensures { specs.IsFixed result }
    {
        let mut tables = Tables::new(size);
        tables.set(fixed_lengths(), fixed_distances(), tables.most);
        tables
    }
}
