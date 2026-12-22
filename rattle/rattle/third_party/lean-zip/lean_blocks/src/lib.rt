// Modified by Anthropic, 2026-12-13

//! Literals and matches, and the blocks that lean-zip makes of them.

#![total]

mod block;
mod codes;
mod header;
mod lengths;
mod plan;
mod sink;
mod spelling;
mod tokens;

pub use common::{distance_extra, distance_symbol, length_extra, length_symbol};
pub use tokens::{ALL, NEAR};
use block::{write_planned, write_stored};
use core::marker::Model;
use plan::Plan;
use sink::Sink;
use tokens::{HIGH, Seen};

/// Writes a stream of stored blocks, and gives its length.
pub fn store(input: &[u8], out: &mut [u8]) -> usize
    requires { specs.deflate_bound (length input.now) ≤ length out.old }
    ensures { specs.Deflated input.now out.new result }
{
    let mut sink = Sink::new(out, 0);
    write_stored(input, 0, input.len(), true, &mut sink);
    sink.align();
    sink.finish()
}

/// The code lengths for these counts, laid out as the counts are. The end's count is given.
pub fn code_lengths(counts: &[u32; ALL]) -> [u8; ALL] {
    let mut lengths = [0; ALL];
    lengths::code_lengths(&counts[..286], false, &mut lengths[..286]);
    lengths::code_lengths(&counts[NEAR..NEAR + 30], false, &mut lengths[NEAR..]);
    lengths
}

/// Where blocks end. The number is how many tokens lie between checks for a change in their statistics.
#[derive(Clone, Copy)]
pub enum Cuts {
    Never,
    IfSmaller(usize),
    Always(usize),
}

/// Tokens for the first bytes of an input.
#[derive(Drop)]
pub struct Tokens<'a> {
    input: &'a [u8],
    all: Vec<u32>,
    seen: Seen,
    ghost walks: { specs.Walks input.now 0 all },
}

impl<'a> Model for Tokens<'a> {
    ghost Value = { specs.Progress };
    ghost Tokens = { λ input all _. specs.progress input.now all };
    ghost any = { specs.progress [] [] };
}

impl<'a> Tokens<'a> {
    pub fn new(input: &'a [u8]) -> Tokens<'a>
        ensures { specs.Reaches result input.now 0 }
    {
        Tokens {
            input,
            all: Vec::with_capacity(input.len()),
            seen: [0; HIGH + 256],
        }
    }

    #[inline(always)]
    fn push(&mut self, token: u32)
        requires { specs.IsToken token × specs.IsAt self.old.input self.old.at (specs.item token) }
        ensures { specs.Reaches self.new self.old.input (self.old.at + specs.width (specs.item token)) }
    {
        self.all.push(token);
    }

    #[inline(always)]
    fn see(&mut self, part: usize)
        requires { part < 768 }
        ensures { self.new ≡ self.old }
    {
        self.seen[part] = self.seen[part].wrapping_add(1);
    }

    #[inline(always)]
    pub fn literal(&mut self, byte: u8)
        requires { specs.get_elem? self.old.input self.old.at ≡ Some byte }
        ensures { specs.Reaches self.new self.old.input (self.old.at + 1) }
    {
        self.push(byte as u32);
        self.see(byte as usize);
    }

    #[inline(always)]
    pub fn repeat(&mut self, distance: usize, len: usize)
        requires { specs.IsMatch self.old.input self.old.at distance len }
        ensures { specs.Reaches self.new self.old.input (self.old.at + len) }
    {
        let far = distance_symbol(distance);
        self.push((len + 253 + (distance - 1) * 512 + (far + 1) * 0x100_0000) as u32);
        self.see(len + 253);
        self.see(HIGH + 1 + far);
    }

    /// The bytes from `from` to `to`, each as a literal.
    #[inline(always)]
    pub fn literals(&mut self, from: usize, to: usize)
        requires { (from ≡ self.old.at) × (from ≤ to) × (to ≤ length self.old.input) }
        ensures { specs.Reaches self.new self.old.input to }
    {
        let (input, mut at) = (self.input, from);
        'bytes: while at < to {
            self.literal(input[at]);
            at += 1;
        }
    }

    fn follow(&self, plan: &Plan, out: &mut [u8]) -> usize
        requires { self.now.at ≡ length self.now.input }
        ensures { result ≤ length out.new → specs.Deflates self.now.input (take result out.new) }
    {
        let mut sink = Sink::new(out, self.input.len());
        write_planned(self.input, &self.all, plan, &mut sink);
        sink.align();
        sink.finish()
    }

    /// Writes as much of the stream as fits, and gives its length.
    pub fn write(&self, cuts: Cuts, out: &mut [u8]) -> usize
        requires { self.now.at ≡ length self.now.input }
        ensures { result ≤ length out.new → specs.Deflates self.now.input (take result out.new) }
    {
        let whole = Plan::whole(&self.seen, self.input.len());
        let (apart, most) = match cuts {
            Cuts::Never => return self.follow(&whole, out),
            Cuts::IfSmaller(apart) => (apart, whole.bytes),
            Cuts::Always(apart) => (apart, u64::MAX),
        };
        let cut = Plan::at_changes(&self.all, self.input.len(), apart);
        self.follow(
            if cut.parts.len() > 1 && cut.bytes <= most {
                &cut
            } else {
                &whole
            },
            out,
        )
    }

    /// Writes these tokens as one block, or the others in blocks of 8192 unless that is longer.
    pub fn write_or(&self, others: &Tokens, out: &mut [u8]) -> usize
        requires { (self.now.at ≡ length self.now.input) × (others.now ≡ self.now) }
        ensures { result ≤ length out.new → specs.Deflates self.now.input (take result out.new) }
    {
        let (whole, cut) = (
            Plan::whole(&self.seen, self.input.len()),
            Plan::even(&others.all, 8192),
        );
        if whole.bytes < cut.bytes {
            self.follow(&whole, out)
        } else {
            others.follow(&cut, out)
        }
    }
}
