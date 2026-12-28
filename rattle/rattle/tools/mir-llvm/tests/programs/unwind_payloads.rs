#![panic(unwind)]
use std::any::Any;
use std::hint::black_box;
use std::panic;

fn kind(payload: &(dyn Any + Send)) -> String {
    if let Some(text) = payload.downcast_ref::<&'static str>() {
        format!("&str {text:?}")
    } else if let Some(text) = payload.downcast_ref::<String>() {
        format!("String {text:?}")
    } else {
        "something else".to_string()
    }
}

fn show(name: &str, run: fn()) {
    match panic::catch_unwind(run) {
        Ok(()) => println!("{name}: no panic"),
        Err(payload) => println!("{name}: {}", kind(&*payload)),
    }
}

fn main() {
    panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        println!("hook: {} {}", payload.is::<&'static str>(), payload.is::<String>());
    }));
    show("literal", || panic!("text"));
    show("braces", || panic!("a {{b}}"));
    show("empty", || panic!());
    show("hole", || panic!("text {}", black_box(7)));
    show("captured", || {
        let n = black_box(3);
        panic!("text {n}")
    });
    show("assert", || assert!(black_box(1) == 2));
    show("assert with text", || assert!(black_box(false), "said"));
    show("assert with a hole", || assert!(black_box(false), "said {}", black_box(1)));
    show("assert_eq", || assert_eq!(black_box(1), 2));
    show("unreachable", || unreachable!());
    show("unreachable with text", || unreachable!("here"));
    show("todo", || todo!());
    show("unreachable with a hole", || unreachable!("here {}", black_box(1)));
    show("todo with text", || todo!("later"));
    show("unimplemented", || unimplemented!());
    show("unimplemented with a hole", || unimplemented!("later {}", black_box(2)));
    show("expect", || {
        black_box(Err::<u8, u8>(4)).expect("a value");
    });
    show("unwrap of an error", || {
        black_box(Err::<u8, u8>(4)).unwrap();
    });
    show("any text", || panic::panic_any("any"));
    show("any string", || panic::panic_any("any".to_string()));
    show("any number", || panic::panic_any(5u8));
}
