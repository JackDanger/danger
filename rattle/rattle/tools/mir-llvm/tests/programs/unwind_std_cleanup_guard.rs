#![panic(unwind)]
use std::panic;
use std::sync::Mutex;

static LOG: Mutex<Vec<&'static str>> = Mutex::new(Vec::new());

struct Logs;

impl Drop for Logs {
    fn drop(&mut self) {
        let mut log = LOG.lock().unwrap();
        log.push("dropped during cleanup");
        println!("panicking in drop: {}", std::thread::panicking());
    }
}

fn main() {
    let result = panic::catch_unwind(|| {
        let _logs = Logs;
        panic!("unwinding through a destructor that locks");
    });
    println!("caught: {}", result.is_err());
    println!("panicking after: {}", std::thread::panicking());
    println!("poisoned: {}", LOG.is_poisoned());
    println!("log: {:?}", *LOG.lock().unwrap());
}
