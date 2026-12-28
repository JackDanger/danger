// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

//! Races small programs over the orderings that a compiler has to keep, and fails if a forbidden
//! outcome shows.
//!
//! A row marked `allowed` drops an ordering that the program would need. The `plain` ones are controls: they
//! use no atomic access, so on weak hardware their outcome shows, and the run could have caught a missing
//! barrier. With the argument `weak`, the run also fails when `mp plain` never shows, as it never does on
//! x86-64 or under qemu. The `relaxed` ones are no controls, since every atomic load is compiled as an
//! acquiring one.

use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering, fence};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;

const CELLS: usize = 256;

#[repr(align(128))]
struct Line(AtomicU32);

fn lines() -> Vec<Line> {
    (0..CELLS).map(|_| Line(AtomicU32::new(0))).collect()
}

struct Shared {
    x: Vec<Line>,
    y: Vec<Line>,
    seen: [Vec<Line>; 4],
    /// How many of the racing threads have come to each cell, over all rounds.
    ready: Vec<Line>,
    arrived: AtomicUsize,
}

fn wait(done: impl Fn() -> bool) {
    let mut spins = 0u32;
    while !done() {
        spins += 1;
        if spins % 4096 == 0 { thread::yield_now() } else { std::hint::spin_loop() }
    }
}

impl Shared {
    fn meet(&self, all: usize, at: usize) {
        self.arrived.fetch_add(1, Ordering::SeqCst);
        wait(|| self.arrived.load(Ordering::SeqCst) >= all * at);
    }

    /// Brings the threads to cell `i` at once, give or take a random delay. Each first takes some of
    /// the cell's lines into its cache or out of the other's, since an access that hits can overtake
    /// one that misses.
    fn line_up(&self, i: usize, all: u32, round: u32, random: &mut u32) {
        *random ^= *random << 13;
        *random ^= *random >> 17;
        *random ^= *random << 5;
        for (cell, how) in [(x(self, i), *random >> 8), (y(self, i), *random >> 16)] {
            match how % 4 {
                0 => cell.store(0, Ordering::Relaxed),
                1 | 2 => drop(std::hint::black_box(cell.load(Ordering::Relaxed))),
                _ => {}
            }
        }
        self.ready[i].0.fetch_add(1, Ordering::SeqCst);
        wait(|| self.ready[i].0.load(Ordering::SeqCst) >= all * (round + 1));
        for k in 0..*random % 32 {
            std::hint::black_box(k);
        }
    }
}

/// Another line than `i`'s, so that one access can wait while the next goes ahead.
fn away(i: usize) -> usize {
    (i * 37 + 11) % CELLS
}

fn note(s: &Shared, which: usize, i: usize, value: u32) {
    s.seen[which][i].0.store(value, Ordering::Relaxed);
}

fn seen(s: &Shared, which: usize, i: usize) -> u32 {
    s.seen[which][i].0.load(Ordering::Relaxed)
}

type Body = fn(&Shared, usize);

fn race(rounds: usize, bodies: &[Body], shows: fn(&Shared, usize) -> bool) -> usize {
    let shared = Arc::new(Shared {
        x: lines(),
        y: lines(),
        seen: [lines(), lines(), lines(), lines()],
        ready: lines(),
        arrived: AtomicUsize::new(0),
    });
    let all = bodies.len() + 1;
    let threads: Vec<_> = bodies
        .iter()
        .zip(1u32..)
        .map(|(&body, seed)| {
            let s = Arc::clone(&shared);
            thread::spawn(move || {
                let mut random = seed.wrapping_mul(0x9E37_79B9);
                for round in 0..rounds {
                    s.meet(all, 2 * round + 1);
                    for i in 0..CELLS {
                        s.line_up(i, all as u32 - 1, round as u32, &mut random);
                        body(&s, i);
                    }
                    s.meet(all, 2 * round + 2);
                }
            })
        })
        .collect();
    let mut shown = 0;
    for round in 0..rounds {
        for i in 0..CELLS {
            shared.x[i].0.store(0, Ordering::Relaxed);
            shared.y[i].0.store(0, Ordering::Relaxed);
        }
        shared.meet(all, 2 * round + 1);
        shared.meet(all, 2 * round + 2);
        shown += (0..CELLS).filter(|&i| shows(&shared, i)).count();
    }
    for t in threads {
        t.join().unwrap();
    }
    shown
}

fn x(s: &Shared, i: usize) -> &AtomicU32 {
    &s.x[i].0
}

fn y(s: &Shared, i: usize) -> &AtomicU32 {
    &s.y[away(i)].0
}

/// The reader saw the flag and not the data written before it.
fn stale(s: &Shared, i: usize) -> bool {
    seen(s, 0, i) != 0 && seen(s, 1, i) == 0
}

fn both_missed(s: &Shared, i: usize) -> bool {
    seen(s, 0, i) == 0 && seen(s, 1, i) == 0
}

fn both_early(s: &Shared, i: usize) -> bool {
    seen(s, 0, i) == 1 && seen(s, 1, i) == 1
}

fn disagree(s: &Shared, i: usize) -> bool {
    seen(s, 0, i) == 1 && seen(s, 1, i) == 0 && seen(s, 2, i) == 1 && seen(s, 3, i) == 0
}

/// Accesses that the compiler gives no ordering. They race, which only a control may do.
fn put(cell: &AtomicU32) {
    unsafe { cell.as_ptr().write_volatile(1) }
}

fn get(cell: &AtomicU32) -> u32 {
    unsafe { cell.as_ptr().read_volatile() }
}

macro_rules! read {
    ($s:ident, $i:ident, $first:expr, $middle:expr, $second:expr) => {{
        let a = $first;
        $middle;
        let b = $second;
        note($s, 0, $i, a);
        note($s, 1, $i, b);
    }};
}

use Ordering::{AcqRel, Acquire, Relaxed, Release, SeqCst};

fn locks(rounds: u64) -> bool {
    struct Spin {
        held: AtomicU32,
        a: AtomicU32,
        b: AtomicU32,
    }
    let spin = Arc::new(Spin { held: AtomicU32::new(0), a: AtomicU32::new(0), b: AtomicU32::new(0) });
    let mutex = Arc::new(Mutex::new((0u64, 0u64)));
    let (send, receive) = mpsc::channel::<Box<u64>>();
    let threads: Vec<_> = (0..4u64)
        .map(|t| {
            let (spin, mutex, send) = (Arc::clone(&spin), Arc::clone(&mutex), send.clone());
            thread::spawn(move || {
                let mut torn = 0u64;
                for n in 0..rounds {
                    while spin.held.compare_exchange_weak(0, 1, Acquire, Relaxed).is_err() {
                        std::hint::spin_loop();
                    }
                    let (a, b) = (spin.a.load(Relaxed), spin.b.load(Relaxed));
                    torn += (a != b) as u64;
                    spin.a.store(a + 1, Relaxed);
                    spin.b.store(b + 1, Relaxed);
                    spin.held.store(0, Release);
                    let mut held = mutex.lock().unwrap();
                    torn += (held.0 != held.1) as u64;
                    held.0 += 1;
                    held.1 += 1;
                    drop(held);
                    if n % 64 == 0 {
                        send.send(Box::new(t * rounds + n)).unwrap();
                    }
                }
                torn
            })
        })
        .collect();
    drop(send);
    let sum: u64 = receive.iter().map(|v| *v).sum();
    let torn: u64 = threads.into_iter().map(|t| t.join().unwrap()).sum();
    let sent: u64 = (0..4).map(|t| (0..rounds).step_by(64).map(|n| t * rounds + n).sum::<u64>()).sum();
    let total = 4 * rounds;
    let held = *mutex.lock().unwrap();
    let kept = held == (total, total) && spin.a.load(Relaxed) as u64 == total && spin.b.load(Relaxed) as u64 == total;
    println!("{:<34} {torn} torn, totals {}, messages {}", "locks and a channel", kept, sum == sent);
    torn == 0 && kept && sum == sent
}

fn main() {
    let arguments: Vec<String> = std::env::args().collect();
    let weak = arguments.iter().any(|a| a == "weak");
    let rounds = arguments.iter().find_map(|a| a.parse().ok()).unwrap_or(4000);

    let publish: Body = |s, i| { x(s, i).store(1, Relaxed); y(s, i).store(1, Release); };
    let take: Body = |s, i| read!(s, i, y(s, i).load(Acquire), {}, x(s, i).load(Relaxed));
    let late: Body = |s, i| { x(s, i).store(1, Relaxed); y(s, i).store(1, Relaxed); };
    let early: Body = |s, i| read!(s, i, y(s, i).load(Relaxed), {}, x(s, i).load(Relaxed));

    let rows: Vec<(&str, bool, Vec<Body>, fn(&Shared, usize) -> bool)> = vec![
        ("mp plain", false, vec![
            |s, i| { put(x(s, i)); put(y(s, i)); },
            |s, i| read!(s, i, get(y(s, i)), {}, get(x(s, i))),
        ], stale),
        ("mp plain write, acquire", false, vec![|s, i| { put(x(s, i)); put(y(s, i)); }, take], stale),
        ("mp release, plain read", false, vec![publish, |s, i| read!(s, i, get(y(s, i)), {}, get(x(s, i)))], stale),
        ("mp relaxed", false, vec![late, early], stale),
        ("mp release, relaxed read", false, vec![publish, early], stale),
        ("mp relaxed write, acquire", false, vec![late, take], stale),
        ("mp release acquire", true, vec![publish, take], stale),
        ("mp seqcst", true, vec![
            |s, i| { x(s, i).store(1, SeqCst); y(s, i).store(1, SeqCst); },
            |s, i| read!(s, i, y(s, i).load(SeqCst), {}, x(s, i).load(SeqCst)),
        ], stale),
        ("mp fences", true, vec![
            |s, i| { x(s, i).store(1, Relaxed); fence(Release); y(s, i).store(1, Relaxed); },
            |s, i| read!(s, i, y(s, i).load(Relaxed), fence(Acquire), x(s, i).load(Relaxed)),
        ], stale),
        ("mp swap, acquire", true, vec![|s, i| { x(s, i).store(1, Relaxed); y(s, i).swap(1, AcqRel); }, take], stale),
        ("mp fetch_add release, acquire", true, vec![|s, i| { x(s, i).store(1, Relaxed); y(s, i).fetch_add(1, Release); }, take], stale),
        ("mp exchange release, acquire", true, vec![
            |s, i| { x(s, i).store(1, Relaxed); let _ = y(s, i).compare_exchange(0, 1, Release, Relaxed); },
            take,
        ], stale),
        ("mp release, fetch_add acquire", true, vec![
            publish,
            |s, i| read!(s, i, y(s, i).fetch_add(0, Acquire), {}, x(s, i).load(Relaxed)),
        ], stale),
        ("mp release, exchange acquire", true, vec![
            publish,
            |s, i| read!(s, i, y(s, i).compare_exchange(1, 2, Acquire, Acquire).unwrap_or(0), {}, x(s, i).load(Relaxed)),
        ], stale),
        ("sb plain", false, vec![
            |s, i| { put(x(s, i)); note(s, 0, i, get(y(s, i))); },
            |s, i| { put(y(s, i)); note(s, 1, i, get(x(s, i))); },
        ], both_missed),
        ("sb relaxed", false, vec![
            |s, i| { x(s, i).store(1, Relaxed); note(s, 0, i, y(s, i).load(Relaxed)); },
            |s, i| { y(s, i).store(1, Relaxed); note(s, 1, i, x(s, i).load(Relaxed)); },
        ], both_missed),
        ("sb release acquire", false, vec![
            |s, i| { x(s, i).store(1, Release); note(s, 0, i, y(s, i).load(Acquire)); },
            |s, i| { y(s, i).store(1, Release); note(s, 1, i, x(s, i).load(Acquire)); },
        ], both_missed),
        ("sb seqcst", true, vec![
            |s, i| { x(s, i).store(1, SeqCst); note(s, 0, i, y(s, i).load(SeqCst)); },
            |s, i| { y(s, i).store(1, SeqCst); note(s, 1, i, x(s, i).load(SeqCst)); },
        ], both_missed),
        ("sb seqcst fences", true, vec![
            |s, i| { x(s, i).store(1, Relaxed); fence(SeqCst); note(s, 0, i, y(s, i).load(Relaxed)); },
            |s, i| { y(s, i).store(1, Relaxed); fence(SeqCst); note(s, 1, i, x(s, i).load(Relaxed)); },
        ], both_missed),
        ("sb seqcst swaps", true, vec![
            |s, i| { x(s, i).swap(1, SeqCst); note(s, 0, i, y(s, i).load(SeqCst)); },
            |s, i| { y(s, i).swap(1, SeqCst); note(s, 1, i, x(s, i).load(SeqCst)); },
        ], both_missed),
        // RC11 forbids it, so a relaxed load keeps its order with a later store (`LoadBuffering.antt`).
        ("lb relaxed", true, vec![
            |s, i| { note(s, 0, i, y(s, i).load(Relaxed)); x(s, i).store(1, Relaxed); },
            |s, i| { note(s, 1, i, x(s, i).load(Relaxed)); y(s, i).store(1, Relaxed); },
        ], both_early),
        ("lb acquire", true, vec![
            |s, i| { note(s, 0, i, y(s, i).load(Acquire)); x(s, i).store(1, Relaxed); },
            |s, i| { note(s, 1, i, x(s, i).load(Acquire)); y(s, i).store(1, Relaxed); },
        ], both_early),
        ("lb release", true, vec![
            |s, i| { note(s, 0, i, y(s, i).load(Relaxed)); x(s, i).store(1, Release); },
            |s, i| { note(s, 1, i, x(s, i).load(Relaxed)); y(s, i).store(1, Release); },
        ], both_early),
        ("iriw seqcst", true, vec![
            |s, i| x(s, i).store(1, SeqCst),
            |s, i| y(s, i).store(1, SeqCst),
            |s, i| { note(s, 0, i, x(s, i).load(SeqCst)); note(s, 1, i, y(s, i).load(SeqCst)); },
            |s, i| { note(s, 2, i, y(s, i).load(SeqCst)); note(s, 3, i, x(s, i).load(SeqCst)); },
        ], disagree),
    ];

    let mut right = true;
    for (name, forbidden, bodies, shows) in rows {
        let shown = race(rounds, &bodies, shows);
        let verdict = match (forbidden, shown) {
            (true, 0) => "never, as it must be",
            (true, _) => "FORBIDDEN",
            (false, _) if weak && name == "mp plain" && shown == 0 => "MISSING, so this run proves nothing",
            (false, _) => "allowed",
        };
        right &= !verdict.starts_with(|c: char| c.is_uppercase());
        println!("{name:<34} {shown:>9} of {}  {verdict}", rounds * CELLS);
    }
    right &= locks(rounds as u64 * 10);
    if !right {
        println!("failed");
        std::process::exit(1);
    }
}
