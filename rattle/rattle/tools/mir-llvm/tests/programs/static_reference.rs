use std::hint::black_box;
use std::sync::atomic::{AtomicI8, Ordering};
use std::thread;

static DEFAULT: AtomicI8 = AtomicI8::new(-1);
static SHARED: AtomicI8 = AtomicI8::new(-1);

#[inline(always)]
fn setting(value: &AtomicI8) -> i8 {
    value.load(Ordering::Acquire)
}

fn main() {
    assert_eq!(setting(&DEFAULT), -1);
    assert_eq!(setting(&SHARED), -1);
    let writer = thread::spawn(|| {
        let target = black_box(&SHARED);
        target.store(black_box(42), Ordering::Release);
    });
    writer.join().unwrap();
    println!("{} {}", setting(&DEFAULT), setting(&SHARED));
    assert_eq!(setting(&DEFAULT), -1);
    assert_eq!(setting(&SHARED), 42);
}
