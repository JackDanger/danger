// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Works on the chunks of a slice in parallel, and knows what each thread did.

use std::thread;

/// Calls `work` with the number and the elements of each chunk of `size`, each on a thread of its own.
/// As many threads as chunks may be alive at once, and being refused one aborts.
pub fn each_chunk<T, F>(items: &mut [T], size: usize, work: &F)
where
    T: Send,
    F: Fn(usize, &mut [T]) + Sync,
    requires has_size { 0 < size }
    requires is_ready { specs.AllReady (F-Fn.pre work.now) 0 size items.old }
    ensures { specs.AllDone (λ it. F-Fn.post work.now it tt) 0 size items }
    panics_only_if { (call : _) × (it : _) × F-Fn.call-allows call work it panic }
{
    if !items.is_empty() {
        between(0, (items.len() - 1) / size + 1, items, size, work);
    }
}

/// The chunks have the numbers from `first` up to `end`. Half of them go to a new thread, so the calls
/// nest only as deep as the logarithm of their number.
fn between<T, F>(first: usize, end: usize, items: &mut [T], size: usize, work: &F)
where
    T: Send,
    F: Fn(usize, &mut [T]) + Sync,
    requires { specs.MayStart (F-Fn.pre work.now) first end size items.old }
    ensures { specs.AllDone (λ it. F-Fn.post work.now it tt) first size items }
    panics_only_if { (call : _) × (it : _) × F-Fn.call-allows call work it panic }
{
    let half = (end - first) / 2;
    if half == 0 {
        return work(first, items);
    }
    let middle = first + half;
    let (front, back) = items.split_at_mut(half * size);
    thread::join(
        move ||
            requires { specs.MayStart (F-Fn.pre work.now) first middle size front.old }
            ensures { specs.AllDone (λ it. F-Fn.post work.now it tt) first size front }
            panics_only_if { (call : _) × (it : _) × F-Fn.call-allows call work it panic }
        { between(first, middle, front, size, work) },
        move ||
            requires { specs.MayStart (F-Fn.pre work.now) middle end size back.old }
            ensures { specs.AllDone (λ it. F-Fn.post work.now it tt) middle size back }
            panics_only_if { (call : _) × (it : _) × F-Fn.call-allows call work it panic }
        { between(middle, end, back, size, work) },
    );
}

/// Sets each pixel to the number of its row.
#[never_panics]
pub fn number_rows(pixels: &mut [usize], width: usize)
    requires { 0 < width }
    ensures { (i : ℕ) → i < length pixels.old → specs.get_or pixels.new i 0 ≡ i / width }
{
    let fill = |y: usize, row: &mut [usize]|
        ensures { row.new ≡ specs.replicate (length row.old) y }
    { row.fill(y) };
    each_chunk(pixels, width, &fill);
}
