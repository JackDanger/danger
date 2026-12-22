// chunkset_tpl.h -- inline functions to copy small data chunks.
// For conditions of distribution and use, see copyright notice in zlib.h
// Modified by Anthropic, 2026-12-14

//! Copies in the output.

use bytes::copy32;

/// The room that a fast loop needs for any symbol, since a copy may write past the end of its match.
pub const SLACK: usize = 258 + 64;

/// A match that one copy covers.
#[inline(always)]
pub fn copy_short(window: &mut [u8], end: usize, run: usize, distance: usize) -> usize
    requires room { end + 32 ≤ length window.old }
    requires short { run ≤ 32 × run ≤ distance × distance ≤ end }
    ensures end { result ≡ end + run }
    ensures written { take result window.new ≡ specs.copy_back run distance (take end window.old) }
{
    copy32(window, end - distance, end);
    end + run
}

/// A match of any kind.
#[inline(always)]
pub fn copy(window: &mut [u8], end: usize, run: usize, distance: usize) -> usize
    requires room { end + run + 64 ≤ length window.old }
    requires distance { 1 ≤ distance × distance ≤ end }
    ensures end { result ≡ end + run }
    ensures written { take result window.new ≡ specs.copy_back run distance (take end window.old) }
{
    if distance < 32 {
        return repeat(window, end, run, distance);
    }
    let stop = end + run;
    let mut to = end;
    'far: loop {
        copy32(window, to - distance, to);
        copy32(window, to + 32 - distance, to + 32);
        to += 64;
        if to >= stop {
            return stop;
        }
    }
}

/// The same, with no room to spare.
pub fn copy_exact(window: &mut [u8], end: usize, run: usize, distance: usize) -> usize
    requires room { end + run ≤ length window.old }
    requires distance { 1 ≤ distance × distance ≤ end }
    ensures end { result ≡ end + run }
    ensures written { take result window.new ≡ specs.copy_back run distance (take end window.old) }
{
    let stop = end + run;
    if window.len() - stop >= 64 {
        return copy(window, end, run, distance);
    }
    let mut to = end;
    'bytes: while to < stop {
        window[to] = window[to - distance];
        to += 1;
    }
    stop
}

/// The bytes repeat, so they can come from one place, in steps of whole periods.
#[inline(never)]
fn repeat(window: &mut [u8], end: usize, run: usize, distance: usize) -> usize
    requires room { end + run + 64 ≤ length window.old }
    requires distance { 1 ≤ distance × distance ≤ end × distance < 32 }
    ensures end { result ≡ end + run }
    ensures written { take result window.new ≡ specs.copy_back run distance (take end window.old) }
{
    let stop = end + run;
    if distance == 1 {
        let byte = window[end - 1];
        window.split_at_mut(end).1.split_at_mut(run).0.fill(byte);
        return stop;
    }
    let mut to = end;
    let mut step = distance;
    'near: while to < stop {
        copy32(window, end - distance, to);
        to += step;
        if step <= 16 {
            step += step;
        }
    }
    stop
}
