//! The queue from examples/mpmc_queue.dg (with crossbeam_fix), written by hand in idiomatic Rust,
//! to compare against the native build Danger generates from the .dg file. Same constants, same
//! orderings (SeqCst), same thread layout.
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::sync::Arc;
use std::time::Instant;

const CAP: usize = 1024;
const PER_PRODUCER: u64 = 2_000_000;
const PRODUCERS: usize = 2;
const TOTAL: u64 = PRODUCERS as u64 * PER_PRODUCER;

struct Queue {
    enqueue_pos: AtomicU64,
    dequeue_pos: AtomicU64,
    sequence: [AtomicU64; CAP],
    slot: [AtomicU64; CAP],
}

impl Queue {
    fn new() -> Self {
        Queue {
            enqueue_pos: AtomicU64::new(0),
            dequeue_pos: AtomicU64::new(0),
            sequence: std::array::from_fn(|k| AtomicU64::new(k as u64)),
            slot: std::array::from_fn(|_| AtomicU64::new(0)),
        }
    }

    fn enqueue(&self, value: u64) {
        let mut pos = self.enqueue_pos.load(SeqCst);
        loop {
            let seq = self.sequence[pos as usize % CAP].load(SeqCst);
            if seq == pos && self.enqueue_pos.compare_exchange(pos, pos + 1, SeqCst, SeqCst).is_ok() {
                break;
            }
            pos = self.enqueue_pos.load(SeqCst);
        }
        self.slot[pos as usize % CAP].store(value, SeqCst);
        self.sequence[pos as usize % CAP].store(pos + 1, SeqCst);
    }

    fn try_dequeue(&self) -> Option<u64> {
        let mut pos = self.dequeue_pos.load(SeqCst);
        loop {
            let seq = self.sequence[pos as usize % CAP].load(SeqCst);
            if seq == pos + 1 {
                if self.dequeue_pos.compare_exchange(pos, pos + 1, SeqCst, SeqCst).is_ok() {
                    let value = self.slot[pos as usize % CAP].load(SeqCst);
                    self.sequence[pos as usize % CAP].store(pos + CAP as u64, SeqCst);
                    return Some(value);
                }
                pos = self.dequeue_pos.load(SeqCst);
            } else if seq < pos + 1 {
                if self.enqueue_pos.load(SeqCst) == pos {
                    return None;
                }
                pos = self.dequeue_pos.load(SeqCst);
            } else {
                pos = self.dequeue_pos.load(SeqCst);
            }
        }
    }
}

fn main() {
    let started = Instant::now();
    let queue = Arc::new(Queue::new());
    let producers: Vec<_> = (0..PRODUCERS)
        .map(|p| {
            let queue = Arc::clone(&queue);
            std::thread::spawn(move || {
                for n in 0..PER_PRODUCER {
                    queue.enqueue(p as u64 * 1_000_000_000 + n + 1);
                }
            })
        })
        .collect();
    let mut received = 0;
    let mut checksum = 0u64;
    while received < TOTAL {
        if let Some(v) = queue.try_dequeue() {
            received += 1;
            checksum = checksum.wrapping_add(v);
        }
    }
    for p in producers {
        p.join().unwrap();
    }
    println!("consumer received {received} items, checksum {checksum}");
    eprintln!("handwritten: finished in {:?}", started.elapsed());
}
