use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::thread;

#[cfg(not(feature = "weak"))]
const WRITE: Ordering = Ordering::SeqCst;
#[cfg(not(feature = "weak"))]
const READ: Ordering = Ordering::SeqCst;
#[cfg(feature = "weak")]
const WRITE: Ordering = Ordering::Release;
#[cfg(feature = "weak")]
const READ: Ordering = Ordering::Acquire;

static WANTS: [AtomicBool; 2] = [AtomicBool::new(false), AtomicBool::new(false)];
static TURN: AtomicUsize = AtomicUsize::new(0);
static INSIDE: AtomicU32 = AtomicU32::new(0);

fn enter(me: usize) {
    let other = 1 - me;
    #[cfg(not(feature = "bug"))]
    {
        WANTS[me].store(true, WRITE);
        TURN.store(other, WRITE);
    }
    #[cfg(feature = "bug")]
    {
        TURN.store(other, WRITE);
        WANTS[me].store(true, WRITE);
    }
    while WANTS[other].load(READ) && TURN.load(READ) == other {}
}

fn leave(me: usize) {
    WANTS[me].store(false, WRITE);
}

fn worker(me: usize) {
    enter(me);
    let before = INSIDE.fetch_add(1, Ordering::SeqCst);
    assert_eq!(before, 0, "two threads are in the critical section");
    INSIDE.fetch_sub(1, Ordering::SeqCst);
    leave(me);
}

pub fn at_most_one_inside() -> bool {
    INSIDE.load(Ordering::SeqCst) <= 1
}

fn main() {
    let first = thread::spawn(|| worker(0));
    let second = thread::spawn(|| worker(1));
    first.join().unwrap();
    second.join().unwrap();
}
