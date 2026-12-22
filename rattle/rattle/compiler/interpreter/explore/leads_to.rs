use std::sync::atomic::{AtomicBool, Ordering};

static FLAG: AtomicBool = AtomicBool::new(false);
static DONE: AtomicBool = AtomicBool::new(false);

fn proc_waiter() {
    while !FLAG.load(Ordering::Acquire) {
        std::hint::spin_loop();
    }
    DONE.store(true, Ordering::Release);
}

fn proc_setter() {
    if !cfg!(feature = "bug") {
        FLAG.store(true, Ordering::Release);
    }
}

pub fn always() -> bool {
    true
}

pub fn done() -> bool {
    DONE.load(Ordering::Relaxed)
}

fn main() {
    let waiter = std::thread::spawn(proc_waiter);
    let setter = std::thread::spawn(proc_setter);
    setter.join().unwrap();
    waiter.join().unwrap();
}
