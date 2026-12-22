#![panic(unwind)]
use std::panic;

fn main() {
    let result = panic::catch_unwind(|| {
        let mut values = vec![3, 1, 2];
        values.sort_by(|a, b| {
            if *a == 2 || *b == 2 {
                panic!("comparator");
            }
            a.cmp(b)
        });
        values
    });
    println!("{}", result.is_err());
}
