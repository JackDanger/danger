use std::sync::atomic::{AtomicU64, AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

fn main() {
    let counter = Arc::new(AtomicU64::new(0));
    let largest = Arc::new(AtomicU64::new(0));
    let log = Arc::new(Mutex::new(Vec::new()));
    let ready = Arc::new(AtomicBool::new(false));
    let mut handles = Vec::new();
    for t in 0..4u64 {
        let counter = Arc::clone(&counter);
        let largest = Arc::clone(&largest);
        let log = Arc::clone(&log);
        let ready = Arc::clone(&ready);
        handles.push(thread::spawn(move || {
            while !ready.load(Ordering::Acquire) {
                std::hint::spin_loop();
            }
            let mut local = 0u64;
            for i in 0..100_000u64 {
                counter.fetch_add(1, Ordering::Relaxed);
                local = local.wrapping_add(i * (t + 1));
            }
            largest.fetch_max(local, Ordering::AcqRel);
            let mut old = counter.load(Ordering::SeqCst);
            while let Err(seen) = counter.compare_exchange(old, old + 1, Ordering::SeqCst, Ordering::SeqCst) {
                old = seen;
            }
            log.lock().unwrap().push(t);
            local
        }));
    }
    ready.store(true, Ordering::Release);
    let mut sum = 0u64;
    for handle in handles {
        sum += handle.join().unwrap();
    }
    let mut log = log.lock().unwrap().clone();
    log.sort();
    println!("counter {}", counter.load(Ordering::SeqCst));
    println!("largest {}", largest.load(Ordering::SeqCst));
    println!("sum {}", sum);
    println!("log {:?}", log);
}
