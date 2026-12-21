#![panic(unwind)]
use std::panic;
use std::sync::{Mutex, RwLock};

fn main() {
    let shared = Mutex::new(vec![1, 2, 3]);
    let result = panic::catch_unwind(panic::AssertUnwindSafe(|| {
        let mut guard = shared.lock().unwrap();
        guard.push(4);
        panic!("while holding the lock");
    }));
    println!("caught: {}", result.is_err());
    println!("poisoned: {}", shared.is_poisoned());
    match shared.lock() {
        Ok(_) => println!("lock: ok"),
        Err(error) => println!("lock: poisoned, holding {:?}", *error.into_inner()),
    }
    match shared.try_lock() {
        Ok(_) => println!("try_lock: ok"),
        Err(std::sync::TryLockError::Poisoned(_)) => println!("try_lock: poisoned"),
        Err(std::sync::TryLockError::WouldBlock) => println!("try_lock: would block"),
    }
    shared.clear_poison();
    println!("after clear: {}", shared.is_poisoned());
    let again = panic::catch_unwind(panic::AssertUnwindSafe(|| {
        let _guard = shared.lock().unwrap();
        panic!("again");
    }));
    println!("caught again: {}", again.is_err());
    match shared.into_inner() {
        Ok(values) => println!("into_inner: ok {values:?}"),
        Err(error) => println!("into_inner: poisoned {:?}", error.into_inner()),
    }

    let table = RwLock::new(10);
    let read_panic = panic::catch_unwind(panic::AssertUnwindSafe(|| {
        let _reader = table.read().unwrap();
        panic!("while reading");
    }));
    println!("read panic caught: {}, poisoned: {}", read_panic.is_err(), table.is_poisoned());
    let write_panic = panic::catch_unwind(panic::AssertUnwindSafe(|| {
        let mut writer = table.write().unwrap();
        *writer += 1;
        panic!("while writing");
    }));
    println!("write panic caught: {}, poisoned: {}", write_panic.is_err(), table.is_poisoned());
    match table.read() {
        Ok(value) => println!("read: ok {}", *value),
        Err(error) => println!("read: poisoned {}", *error.into_inner()),
    };
}
