use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};
static N: AtomicU64 = AtomicU64::new(1);
fn main() {
    let a: u128 = black_box(u128::MAX);
    println!("bb max {:x}", a);
    let b: u128 = black_box(0x0123456789abcdef_fedcba9876543210u128);
    println!("bb pat {:x}", b);
    let c: i128 = black_box(-2i128);
    println!("bb neg {}", c);
    let n = N.load(Ordering::Relaxed) as u128;
    let big = (n << 127) | ((n << 64) - 1);
    println!("no bb {:x}", big + big);
}
