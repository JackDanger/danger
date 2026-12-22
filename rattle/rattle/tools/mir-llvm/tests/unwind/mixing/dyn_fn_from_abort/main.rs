#![panic(unwind)]
use std::panic;

fn main() {
    println!("start");
    let f = other::make();
    let caught = panic::catch_unwind(panic::AssertUnwindSafe(|| f(std::hint::black_box(1))));
    println!("not reached: {}", caught.is_err());
}
