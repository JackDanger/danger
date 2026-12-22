use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Counted;

impl Drop for Counted {
    fn drop(&mut self) {
        let seen = DROPS.load(Ordering::Relaxed);
        DROPS.store(seen + 1, Ordering::Relaxed);
    }
}

fn main() {
    let first = Arc::new(Counted);
    let second = Arc::new(Counted);
    let one = thread::spawn(move || drop(first));
    let two = thread::spawn(move || drop(second));
    one.join().unwrap();
    two.join().unwrap();
    assert_eq!(DROPS.load(Ordering::SeqCst), 2, "a drop was lost");
}
