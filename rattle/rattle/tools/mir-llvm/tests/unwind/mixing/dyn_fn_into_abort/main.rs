#![panic(unwind)]
use std::panic;

fn main() {
    println!("start");
    let caught = panic::catch_unwind(|| {
        let f: Box<dyn Fn(u32) -> u32> = Box::new(|n| {
            if n > 0 {
                panic!("boom in the unwind crate's closure");
            }
            n
        });
        other::run_boxed(f, std::hint::black_box(1))
    });
    println!("not reached: {}", caught.is_err());
}
