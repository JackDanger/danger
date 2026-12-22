use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::thread;

const ITEMS: u64 = 200_000;
fn main() {
    let ready = AtomicBool::new(false);
    let slot = AtomicU64::new(0);
    thread::scope(|scope| {
        scope.spawn(|| {
            for i in 1..=ITEMS {
                while ready.load(SeqCst) {}
                slot.store(i, SeqCst);
                ready.store(true, SeqCst);
            }
        });
        scope.spawn(|| {
            let mut sum = 0;
            for _ in 1..=ITEMS {
                while !ready.load(SeqCst) {}
                sum += slot.load(SeqCst);
                ready.store(false, SeqCst);
            }
            println!("sum {sum}");
        });
    });
}
