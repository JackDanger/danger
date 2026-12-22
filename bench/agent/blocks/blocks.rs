use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::thread;

const WORKERS: usize = 8;
const BLOCKS: u64 = 1024;
const STEPS: u64 = 500_000;

fn digest(block: u64) -> u64 {
    let mut state = block + 1;
    for j in 0..STEPS {
        state = state.wrapping_mul(16777619) ^ j;
    }
    state % 1000000007
}

fn main() {
    let next_block = AtomicU64::new(0);
    let combined = AtomicU64::new(0);
    thread::scope(|scope| {
        for i in 0..WORKERS {
            let (next_block, combined) = (&next_block, &combined);
            scope.spawn(move || {
                let mut part = 0;
                let mut count = 0;
                loop {
                    let block = next_block.fetch_add(1, SeqCst);
                    if block >= BLOCKS {
                        break;
                    }
                    part += digest(block);
                    count += 1;
                }
                combined.fetch_add(part, SeqCst);
                let observed = combined.load(SeqCst);
                println!("worker {i} blocks {count} sum {part} observed {observed}");
            });
        }
    });
}
