// Modified by Anthropic, 2026-12-13

//! The data of a block.

use common::{Bits, Error, SLACK, copy, copy_exact, copy_short};
use crate::table::Entry;
use crate::tables::{Tables, distances, lengths};

/// A place in the input and the output, with the root's entry for it.
#[derive(Clone, Copy)]
struct Place {
    bits: Bits,
    entry: Entry,
    end: usize,
}

#[inline(always)]
fn copy_match(window: &mut [u8], end: usize, run: usize, distance: usize, is_ample: bool) -> usize
    requires room { end + run ≤ length window.old }
    requires ample { is_ample ≡ true → end + run + 64 ≤ length window.old }
    requires distance { 1 ≤ distance × distance ≤ end }
    ensures end { result ≡ end + run }
    ensures written { take result window.new ≡ specs.copy_back run distance (take end window.old) }
{
    if !is_ample {
        copy_exact(window, end, run, distance)
    } else if run <= distance.min(32) {
        copy_short(window, end, run, distance)
    } else {
        copy(window, end, run, distance)
    }
}

#[inline(always)]
fn place(tables: &Tables, bits: Bits, end: usize) -> Place
    ensures same { (result.bits ≡ bits) × (result.end ≡ end) }
    ensures looked { (input : List ℕ) → specs.Reads input bits 11 → specs.Looked tables.now input result }
{
    Place {
        bits,
        entry: tables.main.look(bits),
        end,
    }
}

#[derive(Clone, Copy)]
enum Next {
    More(Place),
    End(Bits, usize),
    Failed(Error),
}

/// Takes a literal, a match or the end. The bits and the room may run out unless they are known to be ample.
/// The next lookup comes before a copy, since everything waits for it. Only the contract reads `input`.
#[inline(always)]
fn step(tables: &Tables, input: &[u8], p: Place, is_ample: bool, window: &mut [u8]) -> Next
    requires ready { specs.Ready tables.now }
    requires loaded { specs.Loaded tables.now input.now p }
    requires ample { is_ample ≡ true → 56 ≤ p.bits.count × p.end + 322 ≤ length window.old }
    requires end { p.end ≤ length window.old }
    ensures { specs.Went tables.now input.now 1 p.bits (take p.end window.old) window.new result }
{
    let Place { bits, entry, end } = p;
    let entry = tables.main.follow(entry, bits);
    prove! { specs.Starts tables.now input.now bits (take end window.old) entry };
    if !is_ample && entry.total as u64 > bits.count {
        return Next::Failed(Error::Invalid);
    }
    let after = bits.skip(entry.total as u64);
    if entry.symbol < 256 {
        if !is_ample && end == window.len() {
            return Next::Failed(Error::TooSmall);
        }
        window[end] = entry.symbol as u8;
        return Next::More(place(tables, after, end + 1));
    }
    if entry.symbol == 256 {
        return Next::End(after, end);
    }
    if entry.symbol > 285 {
        return Next::Failed(Error::Invalid);
    }
    let back = tables.back.follow(tables.back.look(after), after);
    let run = lengths().number(entry, bits.word);
    prove! { specs.Copies tables.now input.now bits (take end window.old) after run back };
    if back.symbol > 29 || !is_ample && back.total as u64 > after.count {
        return Next::Failed(Error::Invalid);
    }
    let distance = distances().number(back, after.word);
    if distance > end {
        return Next::Failed(Error::Invalid);
    }
    let mut next = place(tables, after.skip(back.total as u64), end);
    if !is_ample && window.len() - end < run {
        return Next::Failed(Error::TooSmall);
    }
    next.end = copy_match(window, end, run, distance, is_ample);
    Next::More(next)
}

/// Goes on while the input has eight bytes and the output has room.
#[inline(never)]
fn fast(tables: &Tables, input: &[u8], mut p: Place, window: &mut [u8]) -> Next
    requires ready { specs.Ready tables.now }
    requires looked { specs.Reads input.now p.bits 0 × specs.Looked tables.now input.now p }
    requires long { 8 ≤ length input.now × 322 ≤ length window.old × p.end ≤ length window.old }
    ensures { specs.Went tables.now input.now 0 p.bits (take p.end window.old) window.new result }
{
    let (stop, last) = (input.len() - 8, window.len() - SLACK);
    'steps: while p.bits.next <= stop && p.end <= last {
        p.bits = p.bits.refill(input);
        let next = step(tables, input, p, true, window);
        let Next::More(q) = next else { return next };
        p = q;
    }
    Next::More(p)
}

/// One symbol at least.
#[inline(always)]
fn some(tables: &Tables, input: &[u8], bits: Bits, window: &mut [u8], end: usize) -> Next
    requires ready { specs.Ready tables.now }
    requires reads { specs.Reads input.now bits 0 }
    requires end { end ≤ length window.old }
    ensures { specs.Went tables.now input.now 1 bits (take end window.old) window.new result }
{
    let next = step(
        tables,
        input,
        place(tables, bits.fill(input), end),
        false,
        window,
    );
    let Next::More(p) = next else { return next };
    if input.len() < 8 || window.len() < SLACK {
        next
    } else {
        fast(tables, input, p, window)
    }
}

pub fn symbols(
    tables: &Tables,
    input: &[u8],
    mut bits: Bits,
    window: &mut [u8],
    mut end: usize,
) -> Result<(Bits, usize), Error>
    requires ready { specs.Ready tables.now }
    requires reads { specs.Reads input.now bits 0 }
    requires end { end ≤ length window.old }
    ensures { specs.Gives (specs.rest tables.now input.now bits (take end window.old)) input.now window.new result }
{
    'turns: loop {
        match some(tables, input, bits, window, end) {
            Next::More(p) => (bits, end) = (p.bits, p.end),
            Next::End(after, end) => return Ok((after, end)),
            Next::Failed(error) => return Err(error),
        }
    }
}
