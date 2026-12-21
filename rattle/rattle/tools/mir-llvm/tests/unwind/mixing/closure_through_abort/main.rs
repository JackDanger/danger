#![panic(unwind)]
use std::panic;

fn main() {
    println!("start");
    let caught = panic::catch_unwind(|| {
        other::call(|| {
            if std::hint::black_box(true) {
                panic!("boom in the unwind crate's closure");
            }
            1
        })
    });
    println!("not reached: {}", caught.is_err());
}
