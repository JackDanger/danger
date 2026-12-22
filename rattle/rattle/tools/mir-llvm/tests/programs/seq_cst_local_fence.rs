use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

const ROUNDS: u64 = 20_000;

struct Litmus {
    flags: [AtomicU64; 2],
    seen: [AtomicU64; 2],
    started: [AtomicU64; 2],
    finished: [AtomicU64; 2],
}

fn wait_for(counter: &AtomicU64, round: u64) {
    while counter.load(Ordering::Acquire) < round {
        std::hint::spin_loop();
    }
}

fn side(litmus: &Litmus, me: usize) -> u64 {
    let other = 1 - me;
    let mut both_stale = 0;
    for round in 1..=ROUNDS {
        litmus.started[me].store(round, Ordering::Release);
        wait_for(&litmus.started[other], round);
        litmus.flags[me].store(round, Ordering::Relaxed);
        let gate = AtomicU64::new(0);
        gate.store(round, Ordering::SeqCst);
        let saw = litmus.flags[other].load(Ordering::SeqCst);
        litmus.seen[me].store(saw, Ordering::Relaxed);
        litmus.finished[me].store(round, Ordering::Release);
        wait_for(&litmus.finished[other], round);
        if saw < round && litmus.seen[other].load(Ordering::Relaxed) < round {
            both_stale += 1;
        }
    }
    both_stale
}

fn main() {
    let litmus = Arc::new(Litmus {
        flags: [AtomicU64::new(0), AtomicU64::new(0)],
        seen: [AtomicU64::new(0), AtomicU64::new(0)],
        started: [AtomicU64::new(0), AtomicU64::new(0)],
        finished: [AtomicU64::new(0), AtomicU64::new(0)],
    });
    let other = Arc::clone(&litmus);
    let right = thread::spawn(move || side(&other, 1));
    let left = side(&litmus, 0);
    let right = right.join().unwrap();
    println!("{} rounds, both reads stale: {} and {}", ROUNDS, left, right);
}
