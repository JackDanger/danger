#![panic(unwind)]
use std::panic;

fn checked(n: u32) -> u32 {
    if n == 4 {
        panic!("four");
    }
    n * 10
}

fn main() {
    let mapped = panic::catch_unwind(|| Some(4).map(checked));
    println!("map caught: {}", mapped.is_err());
    let kept = panic::catch_unwind(|| Some(3).map(checked));
    println!("map kept: {:?}", kept.ok());
    let summed = panic::catch_unwind(|| (0..10).map(checked).sum::<u32>());
    println!("sum caught: {}", summed.is_err());
    let counted = panic::catch_unwind(|| (0..4).map(checked).filter(|n| n % 20 == 0).count());
    println!("count: {:?}", counted.ok());
}
