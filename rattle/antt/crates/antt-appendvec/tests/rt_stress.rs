// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stress test: one writer appends + publishes (with truncations of the
//! unpublished tail and partial publications) while N readers read random published slots and probe
//! the index; every value is a function of its index, so any torn/stale/misdirected read is caught.
//! Runs for RT_STRESS_SECS seconds (env, default 1) or until the vector's 2^RT_STRESS_CAP_LOG2
//! slots (default 2²²) are nearly full, whichever is first; RT_STRESS_READERS sets the readers.
//! Under Miri (which interprets every access, on a virtual clock) the defaults are 2¹² slots,
//! three readers and no time bound: the run ends when the vector is nearly full. The RT_STRESS_*
//! variables have no effect there: Miri hides the host's environment from the program.
use antt_appendvec::{AppendVec, AtomicIndex};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

fn val(i: usize, epoch: u64) -> u64 {
    (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (epoch << 56) ^ 0xA5A5
}
fn h(i: usize) -> u64 {
    (i as u64)
        .wrapping_mul(0x243F_6A88_85A3_08D3)
        .rotate_left(17)
        | 1
}

#[test]
fn append_while_read_stress() {
    let secs: Option<u64> = std::env::var("RT_STRESS_SECS")
        .ok()
        .and_then(|s| s.parse().ok())
        .or(if cfg!(miri) { None } else { Some(1) });
    let nreaders: usize = std::env::var("RT_STRESS_READERS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(if cfg!(miri) { 3 } else { 8 });
    let cap: usize = std::env::var("RT_STRESS_CAP_LOG2")
        .ok()
        .and_then(|s| s.parse().ok())
        .map(|b: u32| 1usize << b)
        .unwrap_or(if cfg!(miri) { 1 << 12 } else { 1 << 22 });
    // how many checks a reader makes between two looks at the published length
    let round = if cfg!(miri) { 16 } else { 256 };
    let (vec, mut w) = AppendVec::<u64>::with_capacity(cap).expect("reserve");
    let (index, mut iw) = AtomicIndex::with_capacity(cap * 2).expect("index");
    let stop = Arc::new(AtomicBool::new(false));
    let reads = Arc::new(AtomicUsize::new(0));
    // published slots are FINAL: value val(i, 0). Unpublished tail slots may be written with other epochs and truncated.
    let mut readers = Vec::new();
    for r in 0..nreaders {
        let vec = Arc::clone(&vec);
        let index = Arc::clone(&index);
        let stop = Arc::clone(&stop);
        let reads = Arc::clone(&reads);
        readers.push(std::thread::spawn(move || {
            let mut rd = vec.reader();
            let mut seed = 0x1234_5678_9ABC_DEF0u64 ^ (r as u64);
            let mut n = 0usize;
            while !stop.load(Ordering::Relaxed) {
                rd.refresh();
                let len = rd.len();
                if len == 0 {
                    continue;
                }
                for _ in 0..round {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    let i = (seed as usize) % len;
                    let got = rd.get(i);
                    assert_eq!(
                        got,
                        val(i, 0),
                        "reader {r}: slot {i} of {len} read {got:#x}, expected {:#x}",
                        val(i, 0)
                    );
                    // the last few slots as a slice
                    let s = len.saturating_sub(5);
                    let sl = rd.slice(s, len);
                    for (k, x) in sl.iter().enumerate() {
                        assert_eq!(*x, val(s + k, 0), "reader {r}: slice slot {}", s + k);
                    }
                    // index probe: j < len must be found, and is_it must never be offered an id >= visible
                    let j = ((seed >> 20) as usize) % len;
                    let found = index.find(h(j), len as u32, |id| {
                        assert!(
                            (id as usize) < len,
                            "is_it offered id {id} >= visible {len}"
                        );
                        rd.get(id as usize) == val(j, 0) && id as usize == j
                    });
                    assert_eq!(
                        found,
                        Some(j as u32),
                        "reader {r}: index lost {j} (visible {len})"
                    );
                    n += 1;
                }
            }
            reads.fetch_add(n, Ordering::Relaxed);
        }));
    }
    let t0 = Instant::now();
    let mut seed = 0xDEAD_BEEF_CAFE_F00Du64;
    let mut published = 0usize;
    while secs.is_none_or(|s| t0.elapsed() < Duration::from_secs(s)) && w.used() + 200 < cap {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let k = 1 + (seed as usize % 64);
        // write k final slots
        for _ in 0..k {
            let i = w.used();
            let got = w.push(val(i, 0)).expect("push");
            assert_eq!(got, i);
            iw.insert(h(i), i as u32).expect("insert");
        }
        // sometimes scribble a speculative tail with a different epoch and truncate it away again (never published)
        if seed & 3 == 0 {
            let base = w.used();
            for _ in 0..(1 + (seed as usize >> 8) % 32) {
                let i = w.used();
                w.push(val(i, 7)).expect("push");
            }
            w.truncate(base);
        }
        // publish: sometimes only part of what is final
        if seed & 4 == 0 && w.used() > published + 1 {
            let to = published + (w.used() - published) / 2;
            w.publish_to(to);
            published = to;
        } else {
            w.publish();
            published = w.used();
        }
        assert_eq!(vec.len(), published);
    }
    w.publish();
    stop.store(true, Ordering::Relaxed);
    for r in readers {
        r.join().expect("reader panicked");
    }
    eprintln!(
        "stress: {} slots written, {} reader checks, {}, {} readers",
        w.used(),
        reads.load(Ordering::Relaxed),
        secs.map_or("no time bound".to_string(), |s| format!("{s} s")),
        nreaders
    );
    assert!(
        reads.load(Ordering::Relaxed) > if cfg!(miri) { 100 } else { 1000 },
        "readers did almost nothing"
    );
}
