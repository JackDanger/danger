#![panic(unwind)]
use std::thread;

#[derive(Debug)]
struct Custom {
    code: u32,
}

fn main() {
    let handle = thread::spawn(|| -> u32 {
        let who = std::hint::black_box("thread");
        panic!("from the {who}")
    });
    match handle.join() {
        Ok(value) => println!("joined: {value}"),
        Err(payload) => println!("join error: {:?}", payload.downcast_ref::<String>()),
    }
    let fine = thread::spawn(|| 41 + 1);
    println!("fine: {:?}", fine.join().ok());
    let custom = thread::spawn(|| -> u32 { std::panic::panic_any(Custom { code: 7 }) });
    match custom.join() {
        Ok(_) => println!("custom: ok"),
        Err(payload) => println!("custom: {:?}", payload.downcast_ref::<Custom>().map(|it| it.code)),
    }
    let scoped = std::panic::catch_unwind(|| {
        thread::scope(|scope| {
            scope.spawn(|| -> u32 { panic!("scoped, never joined") });
        });
    });
    println!("scope panicked: {}", scoped.is_err());
    thread::scope(|scope| {
        let handle = scope.spawn(|| -> u32 { panic!("scoped, joined") });
        println!("scoped join is err: {}", handle.join().is_err());
    });
    println!("after scopes");
}
