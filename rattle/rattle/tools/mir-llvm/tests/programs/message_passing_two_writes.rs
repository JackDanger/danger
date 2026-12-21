use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;
use std::thread;

const ROUNDS: u32 = 200;

fn main() {
    let mut stale_after_flag = 0;
    for _ in 0..ROUNDS {
        let x = Arc::new(AtomicU32::new(0));
        let y = Arc::new(AtomicU32::new(0));
        let writer = {
            let (x, y) = (x.clone(), y.clone());
            thread::spawn(move || {
                x.store(1, Ordering::Relaxed);
                x.store(2, Ordering::Relaxed);
                y.store(1, Ordering::Relaxed);
            })
        };
        let flag = y.load(Ordering::Relaxed);
        let data = x.load(Ordering::Relaxed);
        if flag == 1 && data == 1 {
            stale_after_flag += 1;
        }
        writer.join().unwrap();
    }
    println!("rounds {ROUNDS}, stale data after the flag {stale_after_flag}");
}
