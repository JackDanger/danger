#![panic(unwind)]
use std::panic;

struct Noisy;

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop in the unwind crate");
    }
}

fn boom(n: u32) -> u32 {
    let _noisy = Noisy;
    if n > 0 {
        panic!("boom in the unwind crate");
    }
    n
}

pub fn guarded(n: u32) -> bool {
    panic::catch_unwind(move || boom(n)).is_err()
}
