// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes literals and matches as the blocks of a deflate stream.

#![total]

mod block;
mod codes;
mod cuts;
mod header;
mod lengths;
mod sink;
mod spelling;
mod third_party;
mod tokens;
mod wide;

pub use common::{distance_extra, length_extra, length_symbol};
pub use cuts::log;
pub use tokens::{ALL, NEAR};
use block::{write_block, write_stored};
use common::distance_symbol;
use core::marker::Model;
use core::slice::chunk_at_mut;
use cuts::Marks;
use sink::Sink;
use spelling::Tables;
use tokens::{move_down, pairs, span};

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

/// A stream for `input` that is being written. The blocks so far stand for the bytes up to `from`, and
/// the tokens that wait for those after.
#[derive(Drop)]
pub struct Blocks<'a> {
    input: &'a [u8],
    from: usize,
    tokens: Vec<u32>,
    count: usize,
    sink: Sink<'a>,
    tables: Box<Tables>,
    // What follows only guides choices.
    seen: [u32; ALL],
    marks: Marks,
    apart: usize,
    is_thorough: bool,
    ghost room: { count ≤ length tokens },
    ghost waiting: { specs.Walks input.now from (take count tokens) },
    ghost written: { specs.Decodes false sink.bits (take from input.now) },
}

impl<'a> Model for Blocks<'a> {
    ghost Value = { specs.Progress };
    ghost Blocks = {
        λ input from tokens count sink _ _ _ _ _. specs.progress input.now sink.last from tokens count
    };
    ghost any = { specs.progress [] [] 0 [] 0 };
}

impl<'a> Blocks<'a> {
    /// The stream goes to the start of `out`. Up to `capacity` tokens wait, and blocks may end about
    /// `apart` tokens apart. A thorough writer tries more codes, and a wide one uses `put_wide`.
    pub fn new(
        input: &'a [u8],
        out: &'a mut [u8],
        capacity: usize,
        apart: usize,
        is_thorough: bool,
        is_wide: bool,
    ) -> Blocks<'a>
        ensures kept { (result.input ≡ input.now) × (result.last ≡ out.new) × (result.capacity ≡ capacity) }
        ensures start { (result.at ≡ 0) × (result.room ≡ capacity) }
    {
        let mut tokens = Vec::new();
        tokens.extend_zeroed(capacity);
        let (sink, tables, marks) = (
            Sink::new(out, input.len()),
            Box::new(Tables::new(is_wide)),
            Marks::new(),
        );
        Blocks {
            input,
            from: 0,
            tokens,
            count: 0,
            sink,
            tables,
            seen: [0; ALL],
            marks,
            apart,
            is_thorough,
        }
    }

    /// How many more tokens fit.
    #[inline(always)]
    pub fn room(&self) -> usize
        ensures { result ≡ self.now.room }
    {
        self.tokens.len() - self.count
    }

    #[inline(always)]
    fn push(&mut self, token: u32)
        requires room { 0 < self.old.room }
        requires next { specs.IsToken token × specs.IsAt self.old.input self.old.at (specs.item token) }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves {
            (self.new.at ≡ self.old.at + specs.width (specs.item token)) × (self.new.room + 1 ≡ self.old.room)
        }
    {
        self.tokens[self.count] = token;
        self.count += 1;
    }

    #[inline(always)]
    fn see(&mut self, symbol: usize, times: u32)
        requires { symbol < types.tokens-ALL }
        ensures { self.new ≡ self.old }
    {
        self.seen[symbol] = self.seen[symbol].wrapping_add(times);
    }

    #[inline(always)]
    pub fn literal(&mut self, byte: u8)
        requires room { 0 < self.old.room }
        requires next { specs.get_elem? self.old.input self.old.at ≡ Some byte }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ self.old.at + 1) × (self.new.room + 1 ≡ self.old.room) }
    {
        self.push(byte as u32);
        self.see(byte as usize, 1);
    }

    /// A literal if `more` is 1, with no branch.
    #[inline(always)]
    pub fn literal_if(&mut self, byte: u8, more: u32)
        requires room { (0 < self.old.room) × (more ≤ 1) }
        requires next { specs.get_elem? self.old.input self.old.at ≡ Some byte }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ self.old.at + more) × (self.new.room + more ≡ self.old.room) }
    {
        self.push_if(byte, more as usize);
        self.see(byte as usize, more);
    }

    /// The same, without counting it.
    #[inline(always)]
    fn push_if(&mut self, byte: u8, more: usize)
        requires room { (0 < self.old.room) × (more ≤ 1) }
        requires next { more ≡ 1 → specs.get_elem? self.old.input self.old.at ≡ Some byte }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ self.old.at + more) × (self.new.room + more ≡ self.old.room) }
    {
        self.tokens[self.count] = byte as u32;
        self.count += more;
    }

    /// The first `len` of the next 16 bytes as literals, with no branch. It leaves them for `see_all` to count.
    #[inline(always)]
    pub fn run(&mut self, next: [u8; 16], len: usize, last: u8)
        requires room { (8 < self.old.room) × (len ≤ 16) }
        requires next { next ≡ take 16 (drop self.old.at self.old.input) }
        requires last { specs.get_elem? self.old.input (self.old.at + len - 1) ≡ Some last }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ self.old.at + len) × (self.old.room ≤ self.new.room + len) }
    {
        *chunk_at_mut(&mut self.tokens, self.count) = pairs(next);
        self.count += len / 2;
        self.push_if(last, len % 2);
    }

    /// Counts literals that `run` wrote.
    pub fn see_all(&mut self, literals: &[u8])
        ensures { self.new ≡ self.old }
    {
        let mut i = 0;
        'literals: while i < literals.len() {
            self.see(literals[i] as usize, 1);
            i += 1;
        }
    }

    /// The bytes from `from` to `to`, each as a literal.
    #[inline(always)]
    pub fn literals(&mut self, from: usize, to: usize)
        requires inside { (from ≡ self.old.at) × (from ≤ to) × (to ≤ length self.old.input) }
        requires room { to ≤ from + self.old.room }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ to) × (self.old.room + from ≤ self.new.room + to) }
    {
        let (input, mut at) = (self.input, from);
        if at < to {
            'pairs: while to - at > 2 {
                self.pair(input[at], input[at + 1], 1);
                at += 2;
            }
            self.pair(input[at], input[to - 1], (to - 1 - at) as u32);
        }
    }

    /// A literal, and a second in the same token if `more` is 1.
    #[inline(always)]
    pub fn pair(&mut self, one: u8, two: u8, more: u32)
        requires room { (0 < self.old.room) × (more ≤ 1) }
        requires one { specs.get_elem? self.old.input self.old.at ≡ Some one }
        requires two { specs.get_elem? self.old.input (self.old.at + more) ≡ Some two }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ self.old.at + 1 + more) × (self.new.room + 1 ≡ self.old.room) }
    {
        self.push(one as u32 + (256 + two as u32) * more * 0x80_0000);
        self.see(one as usize, 1);
        self.see(two as usize, more);
    }

    #[inline(always)]
    pub fn repeat(&mut self, distance: usize, len: usize)
        requires room { 0 < self.old.room }
        requires next { specs.IsMatch self.old.input self.old.at distance len }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ self.old.at + len) × (self.new.room + 1 ≡ self.old.room) }
    {
        let (near, far) = (257 + length_symbol(len), distance_symbol(distance));
        self.push((len + 253 + (distance - 1) * 512 + (far + 1) * 0x100_0000) as u32);
        self.see(near, 1);
        self.see(NEAR + far, 1);
    }

    /// A literal if `len` is 1 and else a match. It works out both and then selects, so it needs no jump.
    #[inline(always)]
    pub fn either(&mut self, byte: u8, distance: usize, len: usize)
        requires room { (0 < self.old.room) × (1 ≤ distance) × (distance ≤ 32768) × (len ≤ 258) }
        requires literal { len < 3 → (len ≡ 1) × (specs.get_elem? self.old.input self.old.at ≡ Some byte) }
        requires repeat { 3 ≤ len → specs.IsMatch self.old.input self.old.at distance len }
        ensures kept { specs.Keeps self.old self.new }
        ensures moves { (self.new.at ≡ self.old.at + len) × (self.new.room + 1 ≡ self.old.room) }
    {
        // The remainder keeps a match's length, and makes 1 a length too.
        let (near, far) = (
            257 + length_symbol((len + 253) % 256 + 3),
            distance_symbol(distance),
        );
        let repeat = (len + 253 + (distance - 1) * 512 + (far + 1) * 0x100_0000) as u32;
        let token = if len < 3 { byte as u32 } else { repeat };
        self.push(token);
        // A literal's token is below every length symbol, and a match's is above.
        self.see(near.min(token as usize), 1);
        self.see(NEAR + far, (len >= 3) as u32);
    }

    /// How often each symbol was seen so far, modulo 2^32. Those of distances start at `NEAR`.
    #[inline(always)]
    pub fn seen(&self) -> &[u32; ALL] {
        &self.seen
    }

    /// Makes room for so many tokens. A block of tokens ends only where this was called, or with the input.
    pub fn reserve(&mut self, at: usize, room: usize)
        requires { (at ≡ self.old.at) × (room ≤ self.old.capacity) }
        ensures kept { specs.Keeps self.old self.new }
        ensures room { (self.new.at ≡ self.old.at) × (room ≤ self.new.room) }
    {
        if self.room() < room {
            self.write_front();
            if self.room() < room.max(self.count) {
                self.write_rest(at);
            }
        } else if self
            .count
            .wrapping_sub(self.marks.place(self.marks.len() - 1))
            >= self.apart
        {
            self.marks.add(self.count, &self.seen);
        }
    }

    /// Ends the stream, and gives its length, which may be more than fits.
    pub fn finish(mut self) -> usize
        requires { self.at ≡ length self.input }
        ensures { result ≤ length self.last → specs.Deflates self.input (take result self.last) }
    {
        self.write_front();
        let counts = self.marks.since(0, &self.seen);
        let Blocks {
            input,
            from,
            tokens,
            count,
            mut sink,
            mut tables,
            is_thorough,
            ..
        } = self;
        write_block(
            input,
            from,
            input.len(),
            &tokens[..count],
            &counts,
            is_thorough,
            true,
            &mut tables,
            &mut sink,
        );
        sink.align();
        sink.finish()
    }

    /// Writes all the blocks that the tokens should be cut into but the last.
    fn write_front(&mut self)
        ensures kept { specs.Keeps self.old self.new }
        ensures at { self.new.at ≡ self.old.at }
    {
        self.marks.add(self.count, &self.seen);
        let done = write_parts(
            self.input,
            &mut self.from,
            &self.tokens[..self.count],
            &mut self.marks,
            self.is_thorough,
            &mut self.tables,
            &mut self.sink,
        );
        move_down(&mut self.tokens, done, self.count);
        self.count -= done;
    }

    /// Writes the tokens as one block.
    fn write_rest(&mut self, to: usize)
        requires { to ≡ self.old.at }
        ensures kept { specs.Keeps self.old self.new }
        ensures room { (self.new.at ≡ self.old.at) × (self.new.room ≡ self.old.capacity) }
    {
        if self.count > 0 {
            let (tokens, counts) = (&self.tokens[..self.count], self.marks.since(0, &self.seen));
            let (t, sink) = (&mut self.tables, &mut self.sink);
            write_block(
                self.input,
                self.from,
                to,
                tokens,
                &counts,
                self.is_thorough,
                false,
                t,
                sink,
            );
            (self.from, self.count) = (to, 0);
        }
        self.marks.start_at(self.marks.len() - 1);
    }
}

/// Does that for `write_front`. Returns how many tokens it wrote.
fn write_parts(
    input: &[u8],
    from: &mut usize,
    tokens: &[u32],
    marks: &mut Marks,
    is_thorough: bool,
    t: &mut Tables,
    sink: &mut Sink,
) -> usize
    requires tokens { specs.Walks input.now from.old tokens.now }
    requires open { specs.Decodes false sink.old.bits (take from.old input.now) }
    ensures rest { (result ≤ length tokens.now) × specs.Walks input.now from.new (drop result tokens.now) }
    ensures span { from.new + specs.span (drop result tokens.now) ≡ from.old + specs.span tokens.now }
    ensures last { sink.new.last ≡ sink.old.last }
    ensures blocks { specs.Decodes false sink.new.bits (take from.new input.now) }
{
    let ends = marks.plan();
    let (mut mark, mut done) = (0, 0);
    'blocks: loop {
        let next = ends[mark] as usize;
        let end = marks.place(next);
        if next <= mark || next + 1 >= marks.len() || end < done || end > tokens.len() {
            break;
        }
        let part = &tokens[done..end];
        let to = *from + span(part, input.len());
        write_block(
            input,
            *from,
            to,
            part,
            &marks.between(mark, next),
            is_thorough,
            false,
            t,
            sink,
        );
        (*from, mark, done) = (to, next, end);
    }
    marks.start_at(mark);
    done
}
