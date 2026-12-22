#![panic(unwind)]
use std::panic;

#[derive(Debug)]
struct Reason(&'static str);

fn main() {
    panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        let text = match payload.downcast_ref::<String>() {
            Some(text) => text.as_str(),
            None => payload.downcast_ref::<&str>().copied().unwrap_or("not text"),
        };
        println!("hook saw: {text}");
    }));
    let first = panic::catch_unwind(|| panic!("first"));
    let second = panic::catch_unwind(|| panic!("second"));
    println!("both caught: {} {}", first.is_err(), second.is_err());
    let custom = panic::catch_unwind(|| panic::panic_any(Reason("typed")));
    match custom {
        Err(payload) => println!("custom: {:?}", payload.downcast_ref::<Reason>()),
        Ok(()) => println!("custom: none"),
    }
    let _ = panic::take_hook();
    println!("done");
}
