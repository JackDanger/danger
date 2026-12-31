// Bounded SPSC lock-free ring buffer throughput kernel (Acquire/Release handoff).

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

const CAP: usize = 1024;
const MASK: usize = CAP - 1;
const ITEMS: u64 = 2_000_000;

struct Ring {
    buf: Vec<AtomicUsize>,
    head: AtomicUsize,
    tail: AtomicUsize,
}

impl Ring {
    fn new() -> Self {
        let mut buf = Vec::with_capacity(CAP);
        for _ in 0..CAP {
            buf.push(AtomicUsize::new(0));
        }
        Self {
            buf,
            head: AtomicUsize::new(0),
            tail: AtomicUsize::new(0),
        }
    }
}

fn main() {
    let ring = Arc::new(Ring::new());
    let prod = Arc::clone(&ring);

    let producer = thread::spawn(move || {
        let mut h = 0usize;
        for i in 1..=ITEMS {
            let val = (i.wrapping_mul(0x9e37_79b9) ^ (i >> 3)) as usize;
            while h.wrapping_sub(prod.tail.load(Ordering::Acquire)) >= CAP {
                std::hint::spin_loop();
            }
            prod.buf[h & MASK].store(val, Ordering::Relaxed);
            h = h.wrapping_add(1);
            prod.head.store(h, Ordering::Release);
        }
    });

    let mut t = 0usize;
    let mut checksum = 0u64;
    for _ in 0..ITEMS {
        while ring.head.load(Ordering::Acquire) == t {
            std::hint::spin_loop();
        }
        let val = ring.buf[t & MASK].load(Ordering::Relaxed) as u64;
        t = t.wrapping_add(1);
        ring.tail.store(t, Ordering::Release);
        checksum = checksum.wrapping_mul(131).wrapping_add(val);
    }

    producer.join().unwrap();
    println!("ring_pipeline {checksum:016x}");
}
