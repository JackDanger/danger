use std::sync::{Arc, Condvar, Mutex};
use std::thread;

fn main() {
    let pair = Arc::new((Mutex::new(false), Condvar::new()));
    let theirs = pair.clone();
    thread::spawn(move || {
        let (lock, ready) = &*theirs;
        let mut done = lock.lock().unwrap();
        while !*done {
            done = ready.wait(done).unwrap();
        }
    });
    #[cfg(not(feature = "bug"))]
    {
        let (lock, ready) = &*pair;
        *lock.lock().unwrap() = true;
        ready.notify_all();
    }
}
