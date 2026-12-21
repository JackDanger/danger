use std::sync::atomic::{AtomicU64, Ordering};

static COUNT: AtomicU64 = AtomicU64::new(0);

fn proc_adder() {
    let by = if cfg!(feature = "bug") { 2 } else { 1 };
    COUNT.fetch_add(by, Ordering::SeqCst);
}

pub fn count() -> u64 {
    COUNT.load(Ordering::SeqCst)
}

pub fn starts(count: &u64) -> bool {
    *count == 0
}

pub fn counts_up(before: &u64, after: &u64) -> bool {
    *after == *before + 1
}

fn main() {
    let first = std::thread::spawn(proc_adder);
    let second = std::thread::spawn(proc_adder);
    first.join().unwrap();
    second.join().unwrap();
    assert!(COUNT.load(Ordering::SeqCst) >= 2);
}
