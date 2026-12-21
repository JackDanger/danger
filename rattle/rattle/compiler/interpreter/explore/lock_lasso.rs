use std::sync::atomic::{AtomicBool, Ordering};

static HELD: AtomicBool = AtomicBool::new(false);
static DONE: AtomicBool = AtomicBool::new(false);

mod spin {
    use std::sync::atomic::{AtomicBool, Ordering};

    pub fn try_take(lock: &AtomicBool) -> bool {
        !lock.swap(true, Ordering::SeqCst)
    }

    pub fn give(lock: &AtomicBool) {
        lock.store(false, Ordering::SeqCst);
    }
}

fn proc_hog() {
    loop {
        while !spin::try_take(&HELD) {}
        spin::give(&HELD);
    }
}

fn proc_starved() {
    loop {
        while !spin::try_take(&HELD) {}
        spin::give(&HELD);
        DONE.store(true, Ordering::SeqCst);
    }
}

pub fn always() -> bool {
    true
}

pub fn done() -> bool {
    DONE.load(Ordering::SeqCst)
}

fn main() {
    let hog = std::thread::spawn(proc_hog);
    let starved = std::thread::spawn(proc_starved);
    starved.join().unwrap();
    hog.join().unwrap();
}
