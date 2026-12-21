#![panic(unwind)]
use std::panic;

fn main() {
    println!("start");
    let caught = panic::catch_unwind(|| other::boom(std::hint::black_box(1)));
    println!("not reached: {}", caught.is_err());
}
