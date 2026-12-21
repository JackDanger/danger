#![panic(unwind)]
use std::panic;

fn third(n: u32) -> u32 {
    if n == 3 {
        panic!("three");
    }
    n * 2
}

fn second(n: u32) -> u32 {
    third(n) + 1
}

fn main() {
    let caught = panic::catch_unwind(|| second(3));
    println!("caught: {}", caught.is_err());
    let fine = panic::catch_unwind(|| second(2));
    println!("fine: {:?}", fine.ok());
    for n in 0..6 {
        match panic::catch_unwind(move || second(n)) {
            Ok(value) => println!("{n} gives {value}"),
            Err(_) => println!("{n} panicked"),
        }
    }
    let seven = std::hint::black_box(7);
    let formatted = panic::catch_unwind(move || -> u32 { panic!("with {}", seven) });
    if let Err(payload) = formatted {
        println!("payload: {:?}", payload.downcast_ref::<String>());
    }
    let nested = panic::catch_unwind(|| {
        let inner = panic::catch_unwind(|| second(3));
        println!("inner caught: {}", inner.is_err());
        second(3)
    });
    println!("outer caught: {}", nested.is_err());
    println!("after all");
}
