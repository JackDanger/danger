use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::thread;

fn main() {
    let count = AtomicU64::new(0);
    thread::scope(|scope| {
        for i in 0..2 {
            let count = &count;
            scope.spawn(move || {
                for _ in 0..2_000_000 {
                    count.fetch_add(1, SeqCst);
                }
                println!("worker {i} observed {}", count.load(SeqCst));
            });
        }
    });
}
