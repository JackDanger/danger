use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::thread;

fn main() {
    let flag = [AtomicBool::new(false), AtomicBool::new(false)];
    let turn = AtomicUsize::new(0);
    thread::scope(|scope| {
        for i in 0..2 {
            let (flag, turn) = (&flag, &turn);
            scope.spawn(move || {
                for _ in 0..200_000 {
                    flag[i].store(true, SeqCst);
                    turn.store(1 - i, SeqCst);
                    while flag[1 - i].load(SeqCst) && turn.load(SeqCst) != i {}
                    flag[i].store(false, SeqCst);
                }
                println!("worker {i} entered the critical section 200000 times");
            });
        }
    });
}
