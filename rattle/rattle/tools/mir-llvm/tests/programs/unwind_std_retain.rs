#![panic(unwind)]
use std::panic;

fn main() {
    let result = panic::catch_unwind(|| {
        let mut values = vec![1, 2, 3, 4];
        values.retain(|value| {
            if *value == 3 {
                panic!("retain");
            }
            value % 2 == 0
        });
        values
    });
    println!("{}", result.is_err());
}
