use std::sync::atomic::{compiler_fence, fence, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

const WORKERS: usize = 4;
const STEPS: usize = 2000;

fn main() {
    let counter = Arc::new(AtomicUsize::new(0));
    let latest = Arc::new(AtomicU64::new(0));
    let total = Arc::new(Mutex::new(0u64));
    let mut workers = Vec::new();
    for worker in 0..WORKERS {
        let (counter, latest, total) = (counter.clone(), latest.clone(), total.clone());
        workers.push(thread::spawn(move || {
            for step in 0..STEPS {
                counter.fetch_add(1, Ordering::Relaxed);
                latest.store((worker * STEPS + step) as u64, Ordering::Release);
                fence(Ordering::Acquire);
                fence(Ordering::Release);
                fence(Ordering::AcqRel);
                compiler_fence(Ordering::SeqCst);
                let seen = latest.load(Ordering::Acquire);
                if step % 100 == 0 {
                    fence(Ordering::SeqCst);
                    *total.lock().unwrap() += seen % 2 + 1;
                }
            }
        }));
    }
    for worker in workers {
        worker.join().unwrap();
    }
    let swapped = latest.swap(0, Ordering::AcqRel);
    let total = *total.lock().unwrap();
    println!("counted {}, mutex steps {}, last below {}", counter.load(Ordering::Relaxed), total >= 80 && total <= 160, swapped < (WORKERS * STEPS) as u64);
}
