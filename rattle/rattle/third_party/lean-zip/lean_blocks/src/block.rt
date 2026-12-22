// Modified by Anthropic, 2026-12-13

//! Blocks (RFC 1951, 3.2.3 to 3.2.7).

use common::{fixed_distances, fixed_lengths};
use crate::header::{BOTH, Header};
use crate::plan::{Part, Plan};
use crate::sink::Sink;
use crate::spelling::{Spelling, Tables};
use crate::tokens::END;

const MOST_STORED: usize = 65535;

/// Writes the tokens and the block's end. Returns whether all had codes.
fn write_tokens(tokens: &[u32], s: &Spelling, sink: &mut Sink) -> bool
    requires { specs.All specs.IsToken tokens.now }
    ensures kept { sink.new.last ≡ sink.old.last }
    ensures all {
        result ≡ true
        → (sink.new ≡ specs.and sink.old (specs.data_bits s.now.near.now s.now.far.now tokens.now))
          × specs.All (specs.IsCoded s.now.near.now s.now.far.now) tokens.now
    }
{
    let written = sink.put_tokens(tokens, s);
    sink.put(s.end as u64, s.near[END] as u64);
    written == tokens.len()
}

fn write_fixed(tokens: &[u32], t: &mut Tables, sink: &mut Sink) -> bool
    requires { specs.All specs.IsToken tokens.now }
    ensures kept { sink.new.last ≡ sink.old.last }
    ensures block { result ≡ true → specs.AddsBlock tokens.now true sink.old.bits sink.new.bits }
{
    let Some(s) = Spelling::new(fixed_lengths(), fixed_distances(), t) else {
        return false
    };
    sink.put(3, 3);
    write_tokens(tokens, &s, sink)
}

fn write_dynamic(
    tokens: &[u32],
    lengths: &[u8; BOTH],
    last: bool,
    t: &mut Tables,
    sink: &mut Sink,
) -> bool
    requires { specs.All specs.IsToken tokens.now }
    ensures kept { sink.new.last ≡ sink.old.last }
    ensures block { result ≡ true → specs.AddsBlock tokens.now last sink.old.bits sink.new.bits }
{
    let Some(header) = Header::new(lengths) else {
        return false
    };
    let (near, far) = lengths.split_at(286);
    let Some(s) = Spelling::new(near, far, t) else {
        return false
    };
    sink.put(last as u64 + 4, 3);
    header.write(286, sink);
    write_tokens(tokens, &s, sink)
}

fn write_parts(tokens: &[u32], parts: &[Part], t: &mut Tables, sink: &mut Sink) -> bool
    requires { specs.All specs.IsToken tokens.now }
    ensures kept { sink.new.last ≡ sink.old.last }
    ensures block { result ≡ true → specs.AddsBlock tokens.now true sink.old.bits sink.new.bits }
{
    let (mut i, mut done) = (0, 0);
    'parts: while i < parts.len() {
        let Part { end, lengths } = &parts[i];
        if *end < done || *end >= tokens.len() {
            return write_dynamic(&tokens[done..], lengths, true, t, sink);
        }
        if !write_dynamic(&tokens[done..*end], lengths, false, t, sink) {
            break;
        }
        (i, done) = (i + 1, *end);
    }
    false
}

/// Writes the bytes from `from` to `to` as they are, in one block or more.
pub(crate) fn write_stored(input: &[u8], from: usize, to: usize, last: bool, sink: &mut Sink)
    requires inside { (from ≤ to) × (to ≤ length input.now) }
    requires open { specs.Decodes false sink.old.bits (take from input.now) }
    ensures kept { sink.new.last ≡ sink.old.last }
    ensures blocks { specs.Decodes last sink.new.bits (take to input.now) }
    ensures size { length sink.new.bits ≤ ((length sink.old.bits + 7) / 8 + specs.deflate_bound (to - from)) * 8 }
{
    let mut at = from;
    'blocks: loop {
        let len = if to - at < MOST_STORED {
            to - at
        } else {
            MOST_STORED
        };
        let is_all = len == to - at;
        sink.put((last & is_all) as u64, 3);
        sink.align();
        sink.put(len as u64, 16);
        sink.put((MOST_STORED - len) as u64, 16);
        sink.put_bytes(&input[at..at + len]);
        if is_all {
            return;
        }
        at += len;
    }
}

/// Writes tokens that stand for the whole input. It stores the input if the plan doesn't suit them.
pub(crate) fn write_planned(input: &[u8], tokens: &[u32], plan: &Plan, sink: &mut Sink)
    requires tokens { specs.Walks input.now 0 tokens.now × (specs.span tokens.now ≡ length input.now) }
    requires open { sink.old.bits ≡ [] }
    ensures kept { sink.new.last ≡ sink.old.last }
    ensures blocks { specs.Decodes true sink.new.bits (take (length input.now) input.now) }
{
    let mut t = Tables::new();
    let is_written = if plan.is_fixed {
        write_fixed(tokens, &mut t, sink)
    } else {
        write_parts(tokens, &plan.parts, &mut t, sink)
    };
    if !is_written {
        sink.clear();
        write_stored(input, 0, input.len(), true, sink);
    }
}
