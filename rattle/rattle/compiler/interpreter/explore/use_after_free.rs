use std::sync::atomic::{AtomicPtr, Ordering};

static SHARED: AtomicPtr<u64> = AtomicPtr::new(std::ptr::null_mut());

fn proc_reader() {
    let found = SHARED.load(Ordering::Acquire);
    if !found.is_null() {
        let value = unsafe { *found };
        assert!(value == 7);
    }
}

fn main() {
    let boxed = Box::into_raw(Box::new(7u64));
    SHARED.store(boxed, Ordering::Release);
    let reader = std::thread::spawn(proc_reader);
    if cfg!(feature = "bug") {
        drop(unsafe { Box::from_raw(boxed) });
    }
    reader.join().unwrap();
    if !cfg!(feature = "bug") {
        drop(unsafe { Box::from_raw(boxed) });
    }
}
