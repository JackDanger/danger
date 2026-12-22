use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::thread;

const N: u64 = 20_000_000;
fn digest(start: u64) -> u64 {
    let mut h = start;
    for j in 0..N {
        h = h.wrapping_mul(16777619) ^ (start + j);
    }
    h % 1000000007
}

fn main() {
    let combined = AtomicU64::new(0);
    thread::scope(|scope| {
        for i in 0..2 {
            let combined = &combined;
            scope.spawn(move || {
                let part = digest(i * N);
                combined.fetch_add(part, SeqCst);
                println!("worker {i} digest {part} observed {}", combined.load(SeqCst));
            });
        }
    });
}
