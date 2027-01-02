#![panic(unwind)]
use std::thread;

struct Noisy(&'static str);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}, panicking: {}", self.0, thread::panicking());
    }
}

fn inner(n: u32) -> u32 {
    let _inner = Noisy("inner");
    if std::hint::black_box(n) == 1 {
        panic!("nothing catches {n}");
    }
    n
}

fn main() {
    let _outer = Noisy("outer");
    let caught = thread::spawn(|| inner(1)).join();
    println!("thread caught: {}", caught.is_err());
    println!("not reached: {}", inner(1));
}
